import FMS1.Defs.RunningTime
import EveryCaterpillar.Defs.Cover
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import EveryCaterpillar.Support.FullOutside
import EveryCaterpillar.Proofs.LemSpread
import EveryCaterpillar.Proofs.LemCoverRounds
import EveryCaterpillar.Proofs.LemPair
import EveryCaterpillar.Proofs.LemThreshold
import EveryCaterpillar.Proofs.LemCount

namespace EveryCaterpillar

open SimpleGraph

/-- The number of rounds when every cover vertex has a leaf exit. Let `T` be a tree with a vertex cover `U`
in which every vertex has a leaf exit and at least `δ ≥ 3` exits, and some vertex has exactly `δ`.
Suppose the process of the induced graph `T[U]`, on its own vertex set and from any start graph that
contains `T[U]`, stops within `M` rounds. Then the `T`-process on any host with more vertices than `T`
stops within `3 + M + δ` rounds. -/
theorem lem_leafy_rounds {V W : Type*} [Fintype V] [Fintype W] (T : SimpleGraph W) (hT : T.IsTree)
    (U : Finset W) (hU : T.IsVertexCover (U : Set W)) (hleaf : ∀ u ∈ U, HasLeafExit T U u)
    (δ : ℕ) (h3 : 3 ≤ δ) (hδ : ∀ u ∈ U, δ ≤ (exits T U u).card)
    (hmin : ∃ u ∈ U, (exits T U u).card = δ) (M : ℕ)
    (hM : ∀ H : SimpleGraph (U : Set W), T.induce (U : Set W) ≤ H →
      FMS1.runningTime (T.induce (U : Set W)) H ≤ M)
    (hn : Fintype.card W < Fintype.card V) (G : SimpleGraph V) :
    FMS1.runningTime T G ≤ 3 + M + δ := by
  classical
  rcases Nat.eq_zero_or_pos (FMS1.runningTime T G) with h0 | h0
  · omega
  obtain ⟨φ, hinj, hφ⟩ := exists_copy_of_pos h0
  have hcov : IsRankedCover T U fun _ => 1 := by
    refine ⟨hU, fun _ _ => le_rfl, fun u hu => ?_⟩
    obtain ⟨q, hq, huq, h⟩ := hleaf u hu
    exact ⟨q, hq, huq, fun c hc hne => absurd (h c hc) hne⟩
  have hF3 : IsFrame T U φ (FMS1.hProcess T G 3) :=
    (lem_spread T U _ hcov 1 (fun _ _ => le_rfl) G 1 φ hinj hφ).2 hn
  have hF : ∀ j, 3 ≤ j → IsFrame T U φ (FMS1.hProcess T G j) := fun j hj =>
    hF3.mono (hProcess_monotone T G hj)
  obtain ⟨u₀, hu₀, hu₀δ⟩ := hmin
  -- outside vertices with many outside neighbours become full
  have hthr : ∀ j, 3 ≤ j → ∀ v, v ∉ φ '' (U : Set W) →
      δ ≤ (outsideNbrs U φ (FMS1.hProcess T G j) v).card + 2 →
      IsFullOutside U φ (FMS1.hProcess T G (j + 1)) v := by
    intro j hj v hv h
    rw [hProcess_succ]
    exact lem_threshold T U hU hn φ _ (hF j hj) u₀ hu₀ (hleaf u₀ hu₀) (by omega) v hv (by omega)
  refine runningTime_le_of_forall_ne fun hne => ?_
  -- phase 1: a full vertex at time `4 + M`
  have hP1 : ∃ z, IsFullOutside U φ (FMS1.hProcess T G (4 + M)) z := by
    obtain ⟨j, hj1, hj2, hj | ⟨x, y, ψ, hxy, hnadj, hψ, himg⟩⟩ :=
      lem_cover_rounds T U hU hn.le φ G 3 hF3 M hM
    · exact absurd hj (hne j (by omega))
    by_contra hno
    push Not at hno
    have hno' : ∀ z, ¬ IsFullOutside U φ (FMS1.hProcess T G (j + 1)) z := fun z hz =>
      hno z (hz.mono (hProcess_monotone T G (by omega)))
    have hc := (lem_count T hT U hU φ _ (hF j hj1) δ hδ (fun v hv _ => by
      by_contra h
      exact hno' v (hthr j hj1 v hv (by omega))) x y hnadj ψ hψ).1
    apply himg
    have hsub : U.image ψ ⊆ U.image φ := by
      intro w hw
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hw
      rcases hc u hu with ⟨a, ha, e⟩ | h
      · exact Finset.mem_image.2 ⟨a, ha, e⟩
      · exact absurd (h.mono (hProcess_monotone T G (Nat.le_succ j))) (hno' _)
    have := Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_image_of_injective _ hψ.1])
    rw [← Finset.coe_image, ← Finset.coe_image, this]
  obtain ⟨z, hz⟩ := hP1
  -- phase 2: `φ(U)` is a clique from time `5 + M` on
  have hcl : ∀ j, 5 + M ≤ j → ∀ a ∈ U, ∀ b ∈ U, a ≠ b →
      (FMS1.hProcess T G j).Adj (φ a) (φ b) := by
    intro j hj a ha b hb hab
    apply hProcess_monotone T G (show 4 + M + 1 ≤ j by omega)
    rw [hProcess_succ]
    exact lem_pair T U hU hn φ _ (hF _ (by omega)) z hz a b ha hb hab (Or.inl (hleaf a ha))
  -- phase 3: the number of full vertices grows
  let D : ℕ → Finset V := fun j =>
    Finset.univ.filter fun v => IsFullOutside U φ (FMS1.hProcess T G j) v
  have hD : ∀ j v, v ∈ D j ↔ IsFullOutside U φ (FMS1.hProcess T G j) v := fun j v => by simp [D]
  have hDsub : ∀ j, D j ⊆ D (j + 1) := fun j v hv =>
    (hD _ _).2 (((hD _ _).1 hv).mono (hProcess_monotone T G (Nat.le_succ j)))
  have hgrow : ∀ i, i ≤ δ - 3 → i + 1 ≤ (D (5 + M + i)).card := by
    intro i
    induction i with
    | zero =>
      intro _
      exact Finset.card_pos.2 ⟨z, (hD _ _).2 (hz.mono (hProcess_monotone T G (by omega)))⟩
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have hlt : (D (5 + M + i)).card < (D (5 + M + i + 1)).card := by
        refine Finset.card_lt_card (lt_of_le_of_ne (hDsub _) fun heq => ?_)
        have hns := hne (5 + M + i) (by omega)
        obtain ⟨x, y, hxy, hn'⟩ : ∃ x y, (FMS1.hProcess T G (5 + M + i + 1)).Adj x y ∧
            ¬ (FMS1.hProcess T G (5 + M + i)).Adj x y := by
          by_contra hno
          push Not at hno
          exact hns (le_antisymm (hProcess_monotone T G (Nat.le_succ _)) fun x y h => hno x y h)
        have hs := hxy
        rw [hProcess_succ] at hs
        obtain ⟨ψ, hψ⟩ := (hStep_adj_iff_copy T _ hxy.ne hn').1 hs
        obtain ⟨-, ⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩ := lem_count T hT U hU φ _ (hF _ (by omega)) δ hδ
          (fun v hv hnf => by
            by_contra h
            exact hnf ((hD _ _).1 (heq ▸ (hD _ _).2 (hthr _ (by omega) v hv (by omega)))))
          x y hn' ψ hψ
        exact hn' (hcl _ (by omega) a ha b hb fun e => hxy.ne (by rw [e]))
      have e : 5 + M + (i + 1) = 5 + M + i + 1 := by omega
      rw [e]
      omega
  have hlast := hgrow (δ - 3) le_rfl
  have e : 3 + M + δ = 5 + M + (δ - 3) + 1 := by omega
  rw [e]
  refine (hF _ (by omega)).eq_top (hcl _ (by omega)) fun v w hv hw hvw => ?_
  by_cases hfull : IsFullOutside U φ (FMS1.hProcess T G (5 + M + (δ - 3))) v
  · exact (hfull.mono (hProcess_monotone T G (Nat.le_succ _))).2 w hvw.symm
  · refine (hthr _ (by omega) v hv ?_).2 w hvw.symm
    have hsub : D (5 + M + (δ - 3)) ⊆ outsideNbrs U φ (FMS1.hProcess T G (5 + M + (δ - 3))) v := by
      intro d hd
      have hd' := (hD _ _).1 hd
      have hdv : v ≠ d := fun e => hfull (e ▸ hd')
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hd'.1, (hd'.2 v hdv).symm⟩
    have := Finset.card_le_card hsub
    omega

end EveryCaterpillar
