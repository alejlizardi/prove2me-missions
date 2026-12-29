import FMS1.Defs.RunningTime
import EveryCaterpillar.Defs.Cover
import EveryCaterpillar.Support.Copy
import EveryCaterpillar.Proofs.LemSpread
import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace EveryCaterpillar

open SimpleGraph

/-- The pair `yy'` outside the image of the copy `φ` is added in one round, by the map `ψ` that sends
`u` to `y`, `x` to `y'`, possibly one leaf at `u` to `φ u`, and agrees with `φ` elsewhere. -/
theorem outside_pair_step {V W : Type*} [Fintype V] {T : SimpleGraph W} {U : Finset W}
    (hU : T.IsVertexCover (U : Set W)) {H : SimpleGraph V} {φ ψ : W → V}
    (hφ : ∀ a b, T.Adj a b → H.Adj (φ a) (φ b))
    (hout : ∀ v ∈ U, ∀ w, w ∉ Set.range φ → H.Adj (φ v) w)
    {u x : W} (hu : u ∈ U) (hx : x ∉ U) (hux : T.Adj u x) (hinj : Function.Injective ψ)
    (hy : ψ u ∉ Set.range φ) (hy' : ψ x ∉ Set.range φ)
    (h : ∀ c, c ≠ u → c ≠ x → (ψ c = φ c ∧ (T.Adj u c → c ∈ U)) ∨
      (ψ c = φ u ∧ ∀ d, T.Adj c d → d = u)) :
    (FMS1.hStep T H).Adj (ψ u) (ψ x) := by
  have hA : ∀ d, T.Adj u d → d ≠ x → H.Adj (ψ d) (ψ u) := by
    intro d hd hdx
    rcases h d hd.ne' hdx with ⟨e, hdU⟩ | ⟨e, -⟩
    · rw [e]; exact hout d (hdU hd) _ hy
    · rw [e]; exact hout u hu _ hy
  have hB : ∀ d, T.Adj x d → d ≠ u → H.Adj (ψ d) (ψ x) := by
    intro d hd hdu
    have hdU : d ∈ U := by
      rcases hU hd with h' | h'
      · exact absurd h' hx
      · exact h'
    rcases h d hdu hd.ne' with ⟨e, -⟩ | ⟨-, e⟩
    · rw [e]; exact hout d hdU _ hy'
    · exact absurd (e x hd.symm) hux.ne'
  refine hStep_adj_of_edge hinj hux fun c d hcd h1 h2 => ?_
  by_cases hcu : c = u
  · subst hcu
    exact (hA d hcd fun e => h1 ⟨rfl, e⟩).symm
  by_cases hcx : c = x
  · subst hcx
    exact (hB d hcd fun e => h2 ⟨rfl, e⟩).symm
  by_cases hdu : d = u
  · subst hdu
    exact hA c hcd.symm hcx
  by_cases hdx : d = x
  · subst hdx
    exact hB c hcd.symm hcu
  rcases h c hcu hcx with ⟨e, -⟩ | ⟨-, e⟩
  · rcases h d hdu hdx with ⟨e', -⟩ | ⟨-, e'⟩
    · rw [e, e']; exact hφ c d hcd
    · exact absurd (e' c hcd.symm) hcu
  · exact absurd (e d hcd) hdu

/-- Two distinct vertices outside the image of the copy are adjacent after one more round. -/
theorem outside_clique_step {V W : Type*} [Fintype V] {T : SimpleGraph W} {U : Finset W}
    (hU : T.IsVertexCover (U : Set W)) {H : SimpleGraph V} {φ : W → V}
    (hφi : Function.Injective φ)
    (hφ : ∀ a b, T.Adj a b → H.Adj (φ a) (φ b))
    (hout : ∀ v ∈ U, ∀ w, w ∉ Set.range φ → H.Adj (φ v) w)
    {u x : W} (hu : u ∈ U) (hx : x ∉ U) (hux : T.Adj u x)
    (hexit : (∀ y, T.Adj u y → y ∉ U → y = x) ∨
      ∃ x', x' ≠ x ∧ x' ∉ U ∧ T.Adj u x' ∧ (∀ c, T.Adj x' c → c = u) ∧
        ∀ y, T.Adj u y → y ∉ U → y = x ∨ y = x')
    {y y' : V} (hy : y ∉ Set.range φ) (hy' : y' ∉ Set.range φ) (hne : y ≠ y') :
    (FMS1.hStep T H).Adj y y' := by
  classical
  have hy1 : ∀ c, φ c ≠ y := fun c e => hy ⟨c, e⟩
  have hy1' : ∀ c, φ c ≠ y' := fun c e => hy' ⟨c, e⟩
  have hxu : x ≠ u := hux.ne'
  rcases hexit with h | ⟨x', hx'x, -, hux', hleaf, h⟩
  · have key := outside_pair_step (ψ := fun c => if c = u then y else if c = x then y' else φ c)
      hU hφ hout hu hx hux ?_ (by simpa using hy) (by simpa [hxu] using hy') ?_
    · simpa [hxu] using key
    · intro c d hcd
      dsimp only at hcd
      split_ifs at hcd with h1 h2 h3 h4 h5 h6 h7 h8
      all_goals first
        | exact hφi hcd
        | exact absurd hcd hne
        | exact absurd hcd.symm hne
        | exact absurd hcd (hy1 _)
        | exact absurd hcd.symm (hy1 _)
        | exact absurd hcd (hy1' _)
        | exact absurd hcd.symm (hy1' _)
        | simp_all
    · intro c hcu hcx
      refine Or.inl ⟨by simp [hcu, hcx], fun huc => ?_⟩
      by_contra hc
      exact hcx (h c huc hc)
  · have hx'u : x' ≠ u := hux'.ne'
    have key := outside_pair_step
      (ψ := fun c => if c = u then y else if c = x then y' else if c = x' then φ u else φ c)
      hU hφ hout hu hx hux ?_ (by simpa using hy) (by simpa [hxu] using hy') ?_
    · simpa [hxu] using key
    · intro c d hcd
      dsimp only at hcd
      split_ifs at hcd
      all_goals first
        | exact hφi hcd
        | exact absurd hcd hne
        | exact absurd hcd.symm hne
        | exact absurd hcd (hy1 _)
        | exact absurd hcd.symm (hy1 _)
        | exact absurd hcd (hy1' _)
        | exact absurd hcd.symm (hy1' _)
        | exact absurd (hφi hcd).symm ‹_›
        | exact absurd (hφi hcd) ‹_›
        | simp_all
    · intro c hcu hcx
      by_cases hc' : c = x'
      · subst hc'
        exact Or.inr ⟨by simp [hcu, hcx], hleaf⟩
      · refine Or.inl ⟨by simp [hcu, hcx, hc'], fun huc => ?_⟩
        by_contra hc
        rcases h c huc hc with e | e
        · exact hcx e
        · exact hc' e

/-- A ranked cover with a vertex of few exits. Let `T` be a tree on at least 3 vertices with a ranked
cover `(U, r)`, all ranks at most `ρ`. Suppose some `u ∈ U` has only one neighbour `x` outside `U`, or
exactly two, `x` and `x'`, where `x'` is a leaf of `T`. Then on every host with at least `2|T|`
vertices the `T`-process stops within `4 + ρ` rounds. -/
theorem lem_few_exits {V W : Type*} [Fintype V] [Fintype W] (T : SimpleGraph W) (hT : T.IsTree)
    (h3 : 3 ≤ Fintype.card W) (U : Finset W) (r : W → ℕ) (hU : IsRankedCover T U r) (ρ : ℕ)
    (hρ : ∀ u ∈ U, r u ≤ ρ) (u x : W) (hu : u ∈ U) (hx : x ∉ U) (hux : T.Adj u x)
    (hexit : (∀ y, T.Adj u y → y ∉ U → y = x) ∨
      ∃ x', x' ≠ x ∧ x' ∉ U ∧ T.Adj u x' ∧ (∀ c, T.Adj x' c → c = u) ∧
        ∀ y, T.Adj u y → y ∉ U → y = x ∨ y = x')
    (hn : 2 * Fintype.card W ≤ Fintype.card V) (G : SimpleGraph V) :
    FMS1.runningTime T G ≤ 4 + ρ := by
  classical
  refine runningTime_le_of_forall_ne fun hne => ?_
  have hpos : 0 < FMS1.runningTime T G := by
    by_contra h0
    have h0' : FMS1.runningTime T G = 0 := by omega
    have hmem := Nat.sInf_mem (FMS1.runningTime_set_nonempty T G)
    exact hne _ (by omega : FMS1.runningTime T G < 4 + ρ) hmem
  obtain ⟨φ, hφi, hφ⟩ := exists_copy_of_pos hpos
  -- time 1 + ρ
  have t1 : ∀ v ∈ U, ∀ w, w ∉ Set.range φ → (FMS1.hProcess T G (1 + ρ)).Adj (φ v) w :=
    fun v hv w hw => hProcess_monotone T G (Nat.add_le_add_left (hρ v hv) 1)
      ((lem_spread T U r hU ρ hρ G 1 φ hφi hφ).1 v hv w hw)
  -- time 2 + ρ
  have t2 : ∀ y y', y ∉ Set.range φ → y' ∉ Set.range φ → y ≠ y' →
      (FMS1.hProcess T G (1 + ρ + 1)).Adj y y' := by
    intro y y' hy hy' hyy
    rw [hProcess_succ]
    exact outside_clique_step hU.cover hφi
      (fun a b hab => hProcess_monotone T G (Nat.le_add_right 1 ρ) (hφ a b hab)) t1 hu hx hux
      hexit hy hy' hyy
  have hZ : ∀ z, z ∈ (Finset.univ.image φ)ᶜ ↔ z ∉ Set.range φ := by
    intro z
    simp
  have hcard : Fintype.card W ≤ ((Finset.univ.image φ)ᶜ).card := by
    rw [Finset.card_compl, Finset.card_image_of_injective _ hφi, Finset.card_univ]
    omega
  -- time 3 + ρ
  have t3 : ∀ q p, q ∉ Set.range φ → p ∈ Set.range φ →
      (FMS1.hProcess T G (1 + ρ + 1 + 1)).Adj q p := by
    intro q p hq hp
    rw [hProcess_succ]
    refine hStep_adj_of_hub hT (by omega) (fun e => hq (e ▸ hp))
      ((Finset.univ.image φ)ᶜ.erase q) ?_ ?_ ?_ ?_
    · intro z hz
      rw [Finset.mem_erase, hZ] at hz
      exact t2 q z hq hz.2 hz.1.symm
    · intro h
      rw [Finset.mem_erase, hZ] at h
      exact h.2 hp
    · intro z hz z' hz' hzz
      rw [Finset.mem_erase, hZ] at hz hz'
      exact t2 z z' hz.2 hz'.2 hzz
    · rw [Finset.card_erase_of_mem ((hZ q).2 hq)]
      omega
  have hm' : FMS1.hProcess T G (1 + ρ + 1) ≤ FMS1.hProcess T G (1 + ρ + 1 + 1) :=
    hProcess_monotone T G (Nat.le_succ _)
  -- time 4 + ρ
  have t4 : ∀ p q, p ≠ q → (FMS1.hProcess T G (1 + ρ + 1 + 1 + 1)).Adj p q := by
    intro p q hpq
    have hs : FMS1.hProcess T G (1 + ρ + 1 + 1) ≤ FMS1.hProcess T G (1 + ρ + 1 + 1 + 1) :=
      hProcess_monotone T G (Nat.le_succ _)
    by_cases hp : p ∈ Set.range φ
    · by_cases hq : q ∈ Set.range φ
      · rw [hProcess_succ]
        refine hStep_adj_of_hub hT (by omega) hpq (Finset.univ.image φ)ᶜ ?_ ?_ ?_ (by omega)
        · intro z hz
          exact (t3 z p ((hZ z).1 hz) hp).symm
        · intro h
          exact (hZ q).1 h hq
        · intro z hz z' hz' hzz
          exact hm' (t2 z z' ((hZ z).1 hz) ((hZ z').1 hz') hzz)
      · exact hs (t3 q p hq hp).symm
    · by_cases hq : q ∈ Set.range φ
      · exact hs (t3 p q hp hq)
      · exact hs (hm' (t2 p q hp hq hpq))
  rw [show 4 + ρ = 1 + ρ + 1 + 1 + 1 by omega, eq_top_iff]
  intro p q hpq
  exact t4 p q hpq

end EveryCaterpillar
