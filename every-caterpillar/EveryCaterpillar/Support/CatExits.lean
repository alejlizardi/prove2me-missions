import EveryCaterpillar.Defs.Cat
import EveryCaterpillar.Support.CatGraph
import Mathlib.Tactic.Ring

/-! The exits of the cover vertices of the concrete caterpillar `Cat k l`. -/

namespace EveryCaterpillar

open SimpleGraph

variable {k : ℕ} {l : ℕ → ℕ}

/-- Membership in `exits`. -/
theorem mem_exits_iff {W : Type*} [Fintype W] {T : SimpleGraph W} {U : Finset W} {u x : W} :
    x ∈ exits T U u ↔ T.Adj u x ∧ x ∉ U := by
  simp [exits]

/-- If the first position has a leaf, every position with `gap` zero has one. -/
theorem hairy_of_gap (h0 : 1 ≤ l 0) {i : ℕ} (h : gap l i = 0) : 1 ≤ l i := by
  cases i with
  | zero => exact h0
  | succ i =>
    by_contra hc
    have := gap_succ_of_bald (l := l) (i := i) (by omega)
    omega

/-- The leaf number `0` at a spine vertex with a leaf is an exit whose only neighbour is that vertex. -/
theorem cat_leaf_exit (i : Fin k) (h : 1 ≤ l i) :
    (Sum.inr ⟨i, ⟨0, h⟩⟩ : CatVert k l) ∉ catCover k l ∧
    (Cat k l).Adj (.inl i) (.inr ⟨i, ⟨0, h⟩⟩) ∧
    ∀ c, (Cat k l).Adj (.inr ⟨i, ⟨0, h⟩⟩) c → c = .inl i := by
  refine ⟨inr_notMem_catCover _, (cat_adj_leaf _ _).2 rfl, ?_⟩
  rintro (c | c) hc
  · exact congrArg Sum.inl ((cat_leaf_adj _ _).1 hc).symm
  · exact absurd hc (cat_leaf_leaf _ _)

/-- A spine vertex with a leaf has a leaf exit. -/
theorem cat_hasLeafExit (i : Fin k) (h : 1 ≤ l i) :
    HasLeafExit (Cat k l) (catCover k l) (.inl i) :=
  ⟨_, cat_leaf_exit i h⟩

/-- The neighbours of a spine vertex without a leaf are spine vertices next to it. -/
theorem cat_bald_adj {i : Fin k} (h : l i = 0) {y : CatVert k l} (hy : (Cat k l).Adj (.inl i) y) :
    ∃ j : Fin k, y = .inl j ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val) := by
  rcases y with j | y
  · exact ⟨j, rfl, (cat_adj_spine _ _).1 hy⟩
  · have e := (cat_adj_leaf _ _).1 hy
    have hl : l y.1 = 0 := by rw [e, h]
    have := y.2.isLt
    omega

/-- Not in case H, a spine vertex with a leaf has at least three exits. -/
theorem three_le_exits (hH : ¬ CaseH k l) (i : Fin k) (h : 1 ≤ l i) :
    3 ≤ (exits (Cat k l) (catCover k l) (.inl i)).card := by
  by_contra hc
  exact hH (Or.inr ⟨i, h, by omega⟩)

/-- Not in case H and with a leaf at the last position, a cover vertex without a leaf has both spine
neighbours outside the cover: it has exactly two exits and no neighbour in the cover. -/
theorem bald_exits (h1 : 1 ≤ l (k - 1)) (hH : ¬ CaseH k l) (i : Fin k) (h2 : 2 ≤ gap l i)
    (he : Even (gap l i)) :
    IsLoneIn (Cat k l) (catCover k l) (.inl i) ∧
      (exits (Cat k l) (catCover k l) (.inl i)).card = 2 := by
  obtain ⟨j, hj, hl, hg⟩ := gap_pos (l := l) (i := i) (by omega)
  have hi := i.isLt
  have hne : i.val ≠ k - 1 := by
    intro e
    rw [e] at hl
    omega
  have hs : l (i.val + 1) = 0 := by
    by_contra hc
    exact hH (Or.inl ⟨i, by omega, h2, he, by omega⟩)
  have hgs := gap_succ_of_bald hs
  rw [Nat.even_iff] at he
  have ha : (Sum.inl ⟨j, by omega⟩ : CatVert k l) ∉ catCover k l := by
    rw [inl_mem_catCover, Nat.even_iff]
    simp only
    omega
  have hb : (Sum.inl ⟨i.val + 1, by omega⟩ : CatVert k l) ∉ catCover k l := by
    rw [inl_mem_catCover, Nat.even_iff]
    simp only
    omega
  have key : ∀ y, (Cat k l).Adj (.inl i) y →
      y = .inl ⟨j, by omega⟩ ∨ y = .inl ⟨i.val + 1, by omega⟩ := by
    intro y hy
    obtain ⟨m, rfl, hm | hm⟩ := cat_bald_adj hl hy
    · exact Or.inr (congrArg Sum.inl (Fin.ext hm.symm))
    · exact Or.inl (congrArg Sum.inl (Fin.ext (by simp only; omega)))
  constructor
  · intro c hc hy
    rcases key c hy with rfl | rfl
    · exact ha hc
    · exact hb hc
  · classical
    have e : exits (Cat k l) (catCover k l) (.inl i) =
        {.inl ⟨j, by omega⟩, .inl ⟨i.val + 1, by omega⟩} := by
      ext y
      rw [mem_exits_iff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · exact fun h => key y h.1
      · rintro (rfl | rfl)
        · exact ⟨(cat_adj_spine _ _).2 (Or.inr hj.symm), ha⟩
        · exact ⟨(cat_adj_spine _ _).2 (Or.inl rfl), hb⟩
    rw [e, Finset.card_pair]
    intro h
    have := congrArg Fin.val (Sum.inl.inj h)
    simp only at this
    omega

end EveryCaterpillar
