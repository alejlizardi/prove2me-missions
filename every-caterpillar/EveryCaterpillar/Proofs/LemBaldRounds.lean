import FMS1.Defs.RunningTime
import EveryCaterpillar.Defs.Cover
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import EveryCaterpillar.Support.FullOutside
import EveryCaterpillar.Proofs.LemSpread
import EveryCaterpillar.Proofs.LemCoverRounds
import EveryCaterpillar.Proofs.LemPair
import EveryCaterpillar.Proofs.LemOutsideSpread
import EveryCaterpillar.Proofs.LemRigid

namespace EveryCaterpillar

open SimpleGraph

/-- The number of rounds when some cover vertex has exactly two exits. Let `T` be a tree with a ranked cover
`(U, r)`, all ranks at most `ρ`, in which every vertex has at least two exits, and has a leaf exit or no
neighbour in `U`; and let some vertex of `U` have exactly two exits and no neighbour in `U`. Suppose
the process of the induced graph `T[U]`, on its own vertex set and from any start graph that contains
`T[U]`, stops within `M` rounds. Then on any host with at least `2|T|` vertices the `T`-process stops
within `5 + 2ρ + M` rounds, and within `4 + 2ρ + M` rounds if some vertex of `U` has a leaf exit and no
neighbour in `U`. -/
theorem lem_bald_rounds {V W : Type*} [Fintype V] [Fintype W] (T : SimpleGraph W) (hT : T.IsTree)
    (U : Finset W) (r : W → ℕ) (hU : IsRankedCover T U r) (ρ : ℕ) (hρ : ∀ u ∈ U, r u ≤ ρ)
    (h2 : ∀ u ∈ U, 2 ≤ (exits T U u).card)
    (hkind : ∀ u ∈ U, HasLeafExit T U u ∨ IsLoneIn T U u)
    (hbald : ∃ u ∈ U, (exits T U u).card = 2 ∧ IsLoneIn T U u) (M : ℕ)
    (hM : ∀ H : SimpleGraph (U : Set W), T.induce (U : Set W) ≤ H →
      FMS1.runningTime (T.induce (U : Set W)) H ≤ M)
    (hn : 2 * Fintype.card W ≤ Fintype.card V) (G : SimpleGraph V) :
    FMS1.runningTime T G ≤ 5 + 2 * ρ + M ∧
      ((∃ c ∈ U, HasLeafExit T U c ∧ IsLoneIn T U c) → FMS1.runningTime T G ≤ 4 + 2 * ρ + M) := by
  classical
  rcases Nat.eq_zero_or_pos (FMS1.runningTime T G) with h0 | h0
  · exact ⟨by omega, fun _ => by omega⟩
  obtain ⟨φ, hinj, hφ⟩ := exists_copy_of_pos h0
  obtain ⟨u₀, hu₀, hu₀2, hu₀l⟩ := hbald
  have hW2 : 2 ≤ Fintype.card W := hu₀2 ▸ Finset.card_le_univ _
  have hn' : Fintype.card W < Fintype.card V := by omega
  have hF1 : IsFrame T U φ (FMS1.hProcess T G (1 + 2 * ρ)) :=
    (lem_spread T U r hU ρ hρ G 1 φ hinj hφ).2 hn'
  have hF : ∀ j, 1 + 2 * ρ ≤ j → IsFrame T U φ (FMS1.hProcess T G j) := fun j hj =>
    hF1.mono (hProcess_monotone T G hj)
  have hspread : ∀ j, 1 + 2 * ρ ≤ j → ∀ v x y, v ∉ φ '' (U : Set W) → x ∉ φ '' (U : Set W) →
      y ∉ φ '' (U : Set W) → v ≠ y → (FMS1.hProcess T G j).Adj v x →
      (FMS1.hProcess T G (j + 1)).Adj v y := by
    intro j hj v x y hv hx hy hvy hvx
    by_cases hxy : x = y
    · exact hProcess_monotone T G (Nat.le_succ j) (hxy ▸ hvx)
    rw [hProcess_succ]
    exact lem_outside_spread T U hU.cover hn' φ _ (hF j hj) u₀ hu₀ hu₀2 hu₀l v x y hv hx hy hvy
      hxy hvx
  -- phase 1: an edge outside `φ(U)` at time `2 + 2ρ + M`
  have hP1 : (∀ j < 4 + 2 * ρ + M, FMS1.hProcess T G j ≠ FMS1.hProcess T G (j + 1)) →
      ∃ x y, x ∉ φ '' (U : Set W) ∧ y ∉ φ '' (U : Set W) ∧
        (FMS1.hProcess T G (2 + 2 * ρ + M)).Adj x y := by
    intro hne
    obtain ⟨j, hj1, hj2, hj | ⟨x, y, ψ, hxy, hnadj, hψ, himg⟩⟩ :=
      lem_cover_rounds T U hU.cover hn'.le φ G _ hF1 M hM
    · exact absurd hj (hne j (by omega))
    by_contra hno
    push Not at hno
    refine himg (lem_rigid T hT U hU.cover h2 φ _ (hF j hj1) (fun v w hv hw h =>
      hno v w hv hw (hProcess_monotone T G (by omega) h)) x y ?_ ψ hψ)
    by_contra hout
    push Not at hout
    refine hno x y hout.1 hout.2 (hProcess_monotone T G (show j + 1 ≤ _ by omega) ?_)
    rw [hProcess_succ]
    exact hψ.hStep_adj
  -- phase 2: a full vertex, then the outside is a clique
  have hP2 : (∀ j < 4 + 2 * ρ + M, FMS1.hProcess T G j ≠ FMS1.hProcess T G (j + 1)) →
      (∃ z, IsFullOutside U φ (FMS1.hProcess T G (3 + 2 * ρ + M)) z) ∧
      ∀ v w, v ∉ φ '' (U : Set W) → w ∉ φ '' (U : Set W) → v ≠ w →
        (FMS1.hProcess T G (4 + 2 * ρ + M)).Adj v w := by
    intro hne
    obtain ⟨x, y, hx, hy, hxy⟩ := hP1 hne
    have e3 : 3 + 2 * ρ + M = 2 + 2 * ρ + M + 1 := by omega
    have e4 : 4 + 2 * ρ + M = 3 + 2 * ρ + M + 1 := by omega
    have hfull : IsFullOutside U φ (FMS1.hProcess T G (3 + 2 * ρ + M)) x := by
      refine ⟨hx, fun w hw => ?_⟩
      by_cases hwU : w ∈ φ '' (U : Set W)
      · obtain ⟨a, ha, rfl⟩ := hwU
        exact ((hF _ (by omega)).outer a ha x hx).symm
      · rw [e3]
        exact hspread _ (by omega) x y w hx hy hwU hw.symm hxy
    refine ⟨⟨x, hfull⟩, fun v w hv hw hvw => ?_⟩
    rw [e4]
    by_cases hvx : v = x
    · subst hvx
      exact hProcess_monotone T G (Nat.le_succ _) (hfull.2 w hvw.symm)
    · exact hspread _ (by omega) v x w hv hx hw hvw (hfull.2 v hvx).symm
  have hpair : ∀ z, IsFullOutside U φ (FMS1.hProcess T G (3 + 2 * ρ + M)) z →
      ∀ a ∈ U, ∀ b ∈ U, a ≠ b → (HasLeafExit T U a ∨
        (IsLoneIn T U a ∧ ∃ c ∈ U, HasLeafExit T U c ∧ IsLoneIn T U c)) →
      (FMS1.hProcess T G (4 + 2 * ρ + M)).Adj (φ a) (φ b) := by
    intro z hz a ha b hb hab h
    have e4 : 4 + 2 * ρ + M = 3 + 2 * ρ + M + 1 := by omega
    rw [e4, hProcess_succ]
    exact lem_pair T U hU.cover hn' φ _ (hF _ (by omega)) z hz a b ha hb hab h
  constructor
  · refine runningTime_le_of_forall_ne fun hne => ?_
    obtain ⟨⟨z, hz⟩, hO⟩ := hP2 fun j hj => hne j (by omega)
    have e5 : 5 + 2 * ρ + M = 4 + 2 * ρ + M + 1 := by omega
    have hle := hProcess_monotone T G (show 4 + 2 * ρ + M ≤ 5 + 2 * ρ + M by omega)
    refine (hF _ (by omega)).eq_top (fun a ha b hb hab => ?_) fun v w hv hw hvw =>
      hle (hO v w hv hw hvw)
    by_cases hla : HasLeafExit T U a
    · exact hle (hpair z hz a ha b hb hab (Or.inl hla))
    · rw [e5, hProcess_succ]
      have hmem : ∀ v, v ∈ (U.image φ)ᶜ → v ∉ φ '' (U : Set W) := by
        intro v hv h
        rw [← Finset.coe_image] at h
        exact Finset.mem_compl.1 hv h
      refine hStep_adj_of_hub hT hW2 (hinj.ne hab) (U.image φ)ᶜ
        (fun v hv => (hF _ (by omega)).outer a ha v (hmem v hv))
        (fun h => Finset.mem_compl.1 h (Finset.mem_image_of_mem φ hb))
        (fun v hv w hw hvw => hO v w (hmem v hv) (hmem w hw) hvw) ?_
      have h1 := Finset.card_add_card_compl (U.image φ)
      have h2 : (U.image φ).card ≤ U.card := Finset.card_image_le
      have h3 : U.card ≤ Fintype.card W := Finset.card_le_univ U
      omega
  · intro hc
    refine runningTime_le_of_forall_ne fun hne => ?_
    obtain ⟨⟨z, hz⟩, hO⟩ := hP2 hne
    refine (hF _ (by omega)).eq_top (fun a ha b hb hab => ?_) hO
    exact hpair z hz a ha b hb hab ((hkind a ha).imp_right fun h => ⟨h, hc⟩)

end EveryCaterpillar
