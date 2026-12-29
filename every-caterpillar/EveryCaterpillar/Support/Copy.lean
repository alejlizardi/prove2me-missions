import EveryCaterpillar.Support.MonoStart
import EveryCaterpillar.Defs.Cover
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.EquivFin

/-!
# Tools for building copies: one round, extension of partial maps, leaf swap, hub, isomorphic patterns
-/

namespace EveryCaterpillar

open SimpleGraph

variable {V W : Type*}

/-- For a pair `x ≠ y` that is no edge of `G`: it is added in one round iff there is a copy of `T`
through it. -/
theorem hStep_adj_iff_copy [Fintype V] (T : SimpleGraph W) (G : SimpleGraph V) {x y : V}
    (hne : x ≠ y) (hxy : ¬ G.Adj x y) :
    (FMS1.hStep T G).Adj x y ↔ ∃ ψ, IsCopyThrough T G x y ψ :=
  hStep_adj_iff T G hne hxy

/-- A pair with a copy of `T` through it is an edge after one round. -/
theorem IsCopyThrough.hStep_adj [Fintype V] {T : SimpleGraph W} {G : SimpleGraph V} {x y : V}
    {ψ : W → V} (h : IsCopyThrough T G x y ψ) : (FMS1.hStep T G).Adj x y := by
  by_cases hxy : G.Adj x y
  · exact le_hStep T G hxy
  · obtain ⟨a, b, hab, ha, hb⟩ := h.2.2
    have hne : x ≠ y := fun e => hab.ne (h.1 (by rw [ha, hb, e]))
    exact (hStep_adj_iff_copy T G hne hxy).2 ⟨ψ, h⟩

/-- The usual way to build a copy: name the edge `ab` of `T` that goes to the new pair, and check
the other edges. -/
theorem hStep_adj_of_edge [Fintype V] {T : SimpleGraph W} {G : SimpleGraph V} {ψ : W → V}
    (hinj : Function.Injective ψ) {a b : W} (hab : T.Adj a b)
    (h : ∀ c d, T.Adj c d → ¬ (c = a ∧ d = b) → ¬ (c = b ∧ d = a) → G.Adj (ψ c) (ψ d)) :
    (FMS1.hStep T G).Adj (ψ a) (ψ b) := by
  refine IsCopyThrough.hStep_adj (ψ := ψ) ⟨hinj, fun c d hcd => ?_, a, b, hab, rfl, rfl⟩
  by_cases h1 : c = a ∧ d = b
  · exact Or.inr (Or.inl ⟨by rw [h1.1], by rw [h1.2]⟩)
  by_cases h2 : c = b ∧ d = a
  · exact Or.inr (Or.inr ⟨by rw [h2.1], by rw [h2.2]⟩)
  exact Or.inl (h c d hcd h1 h2)

/-- If the first round changes the graph, then `G_1` contains a copy of `T`. -/
theorem exists_copy_of_pos [Fintype V] {T : SimpleGraph W} {G : SimpleGraph V}
    (h : 0 < FMS1.runningTime T G) :
    ∃ φ : W → V, Function.Injective φ ∧
      ∀ a b, T.Adj a b → (FMS1.hProcess T G 1).Adj (φ a) (φ b) := by
  obtain ⟨x, y, hn, hs⟩ := exists_new_adj h
  obtain ⟨φ, hφ⟩ := (hStep_adj_iff_copy T _ hs.ne hn).1 hs
  rw [← hProcess_succ] at hs
  refine ⟨φ, hφ.1, fun a b hab => ?_⟩
  rcases hφ.2.1 a b hab with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hProcess_monotone T G (Nat.zero_le 1) h1
  · rw [h1, h2]; exact hs
  · rw [h1, h2]; exact hs.symm

/-- To bound the running time by `N` one may assume that no round before `N` is stable. -/
theorem runningTime_le_of_forall_ne [Fintype V] {T : SimpleGraph W} {G : SimpleGraph V} {N : ℕ}
    (h : (∀ j < N, FMS1.hProcess T G j ≠ FMS1.hProcess T G (j + 1)) →
      FMS1.hProcess T G N = ⊤) : FMS1.runningTime T G ≤ N := by
  by_contra hN
  exact hN (runningTime_le_of_eq_top (h fun j hj => hProcess_ne_succ (hj.trans (not_le.1 hN))))

/-- Extension of a partial map: if `f` is injective on `A`, and `Z` avoids `f(A)` and has room for the
vertices outside `A`, then there is an injective map that agrees with `f` on `A` and sends all other
vertices into `Z`. -/
theorem exists_extend [Fintype W] (A : Finset W) (f : W → V) (Z : Finset V)
    (hf : Set.InjOn f A) (hZ : ∀ a ∈ A, f a ∉ Z) (hcard : Fintype.card W ≤ A.card + Z.card) :
    ∃ ψ : W → V, Function.Injective ψ ∧ (∀ a ∈ A, ψ a = f a) ∧ ∀ a, a ∉ A → ψ a ∈ Z := by
  classical
  have h1 : Fintype.card {a // a ∉ A} ≤ Fintype.card Z := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_coe]
    omega
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le h1
  refine ⟨fun a => if h : a ∈ A then f a else (g ⟨a, h⟩).1, ?_, ?_, ?_⟩
  · intro a b hab
    by_cases ha : a ∈ A <;> by_cases hb : b ∈ A <;> simp only [ha, hb, dite_true, dite_false] at hab
    · exact hf ha hb hab
    · exact absurd (hab ▸ (g ⟨b, hb⟩).2) (hZ a ha)
    · exact absurd (hab ▸ (g ⟨a, ha⟩).2) (hZ b hb)
    · exact congrArg Subtype.val (g.injective (Subtype.ext hab))
  · intro a ha
    simp [ha]
  · intro a ha
    simp [ha]

/-- Leaf swap: let `φ` be a copy of `T` in `G`, `ab` an edge of `T` and `w` a vertex outside the image
of `φ`. If `w` is adjacent to `φ c` for every neighbour `c ≠ b` of `a`, then `φ b` and `w` are adjacent
after one round. -/
theorem hStep_adj_of_swap [Fintype V] {T : SimpleGraph W} {G : SimpleGraph V} {φ : W → V}
    (hinj : Function.Injective φ) (hφ : ∀ a b, T.Adj a b → G.Adj (φ a) (φ b)) {a b : W}
    (hab : T.Adj a b) {w : V} (hw : ∀ c, φ c ≠ w)
    (h : ∀ c, T.Adj a c → c ≠ b → G.Adj (φ c) w) : (FMS1.hStep T G).Adj (φ b) w := by
  classical
  have key := hStep_adj_of_edge (T := T) (G := G) (ψ := Function.update φ a w) (a := b) (b := a)
    (fun c d hcd => ?_) hab.symm (fun c d hcd h1 h2 => ?_)
  · simpa [Function.update_of_ne hab.ne'] using key
  · by_cases hc : c = a <;> by_cases hd : d = a
    · rw [hc, hd]
    · subst hc
      rw [Function.update_self, Function.update_of_ne hd] at hcd
      exact absurd hcd.symm (hw d)
    · subst hd
      rw [Function.update_self, Function.update_of_ne hc] at hcd
      exact absurd hcd (hw c)
    · rw [Function.update_of_ne hc, Function.update_of_ne hd] at hcd
      exact hinj hcd
  · by_cases hc : c = a
    · subst hc
      have hd : d ≠ b := fun e => h2 ⟨rfl, e⟩ |>.elim
      rw [Function.update_self, Function.update_of_ne hcd.ne']
      exact (h d hcd hd).symm
    · by_cases hd : d = a
      · subst hd
        have hcb : c ≠ b := fun e => h1 ⟨e, rfl⟩
        rw [Function.update_self, Function.update_of_ne hc]
        exact h c hcd.symm hcb
      · rw [Function.update_of_ne hc, Function.update_of_ne hd]
        exact hφ c d hcd

/-- Hub: let `T` be a tree on at least two vertices, `Z` a clique of `G` with at least `|T| - 2`
vertices, `x ≠ y` outside `Z`, and `x` adjacent to all of `Z`. Then `x` and `y` are adjacent after one
round. -/
theorem hStep_adj_of_hub [Fintype V] [Fintype W] {T : SimpleGraph W} (hT : T.IsTree)
    (h2 : 2 ≤ Fintype.card W) {G : SimpleGraph V} {x y : V} (hxy : x ≠ y) (Z : Finset V)
    (hx : ∀ z ∈ Z, G.Adj x z) (hy : y ∉ Z) (hZ : ∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → G.Adj z z')
    (hcard : Fintype.card W ≤ Z.card + 2) : (FMS1.hStep T G).Adj x y := by
  classical
  haveI : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.1 h2
  obtain ⟨q, hq⟩ := hT.exists_vert_degree_one_of_nontrivial
  obtain ⟨a, ha, hau⟩ := (degree_eq_one_iff_existsUnique_adj).1 hq
  have hqa : q ≠ a := ha.ne
  have hxZ : x ∉ Z := fun h => G.loopless.irrefl x (hx x h)
  obtain ⟨ψ, hinj, hA, hB⟩ := exists_extend ({a, q} : Finset W) (fun c => if c = a then x else y) Z
    (by
      intro c hc d hd hcd
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hc hd
      rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> simp_all)
    (by
      intro c hc
      split
      · exact hxZ
      · exact hy)
    (by rw [Finset.card_pair hqa.symm]; omega)
  have e1 : ψ a = x := by rw [hA a (by simp)]; simp
  have e2 : ψ q = y := by rw [hA q (by simp)]; simp [hqa]
  rw [← e1, ← e2]
  refine hStep_adj_of_edge hinj ha.symm fun c d hcd h1 h2' => ?_
  have hc : c ≠ q := by
    rintro rfl
    exact h2' ⟨rfl, hau d hcd⟩
  have hd : d ≠ q := by
    rintro rfl
    exact h1 ⟨hau c hcd.symm, rfl⟩
  by_cases hca : c = a
  · subst hca
    rw [e1]
    exact hx _ (hB d (by simp [hcd.ne', hd]))
  · by_cases hda : d = a
    · subst hda
      rw [e1]
      exact (hx _ (hB c (by simp [hca, hc]))).symm
    · exact hZ _ (hB c (by simp [hca, hc])) _ (hB d (by simp [hda, hd])) (hinj.ne hcd.ne)

/-- One round of a pattern is contained in one round of an isomorphic pattern. -/
theorem hStep_le_of_iso [Fintype V] {W' : Type*} {T : SimpleGraph W} {T' : SimpleGraph W'}
    (e : T ≃g T') (G : SimpleGraph V) : FMS1.hStep T G ≤ FMS1.hStep T' G := by
  intro x y hxy
  by_cases hG : G.Adj x y
  · exact le_hStep T' G hG
  · obtain ⟨ψ, h1, h2, a, b, hab, ha, hb⟩ := (hStep_adj_iff_copy T G hxy.ne hG).1 hxy
    exact IsCopyThrough.hStep_adj (ψ := ψ ∘ e.symm)
      ⟨h1.comp e.symm.injective, fun c d hcd => h2 _ _ (e.symm.map_adj_iff.2 hcd),
        e a, e b, e.map_adj_iff.2 hab, by simp [ha], by simp [hb]⟩

/-- Isomorphic patterns have the same process. -/
theorem hProcess_congr_iso [Fintype V] {W' : Type*} {T : SimpleGraph W} {T' : SimpleGraph W'}
    (e : T ≃g T') (G : SimpleGraph V) (i : ℕ) : FMS1.hProcess T G i = FMS1.hProcess T' G i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [hProcess_succ, hProcess_succ, ih]
    exact le_antisymm (hStep_le_of_iso e _) (hStep_le_of_iso e.symm _)

/-- Isomorphic patterns have the same running time. -/
theorem runningTime_congr_iso [Fintype V] {W' : Type*} {T : SimpleGraph W} {T' : SimpleGraph W'}
    (e : T ≃g T') (G : SimpleGraph V) : FMS1.runningTime T G = FMS1.runningTime T' G := by
  simp only [FMS1.runningTime, hProcess_congr_iso e]

/-- A pattern without edges adds nothing. -/
theorem runningTime_bot [Fintype V] (G : SimpleGraph V) :
    FMS1.runningTime (⊥ : SimpleGraph W) G = 0 := by
  by_contra h
  obtain ⟨x, y, hn, hs⟩ := exists_new_adj (Nat.pos_of_ne_zero h)
  obtain ⟨ψ, hψ⟩ := (hStep_adj_iff_copy _ _ hs.ne hn).1 hs
  obtain ⟨a, b, hab, -⟩ := hψ.2.2
  exact hab

/-- A frame stays a frame when edges are added. -/
theorem IsFrame.mono {T : SimpleGraph W} {U : Finset W} {φ : W → V} {G G' : SimpleGraph V}
    (h : IsFrame T U φ G) (hG : G ≤ G') : IsFrame T U φ G' :=
  ⟨h.injective, fun a ha b hb hab => hG (h.inner a ha b hb hab),
    fun u hu w hw => hG (h.outer u hu w hw)⟩

end EveryCaterpillar
