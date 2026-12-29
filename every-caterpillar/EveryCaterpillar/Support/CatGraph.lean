import EveryCaterpillar.Defs.Cat
import Mathlib.Tactic.Ring

/-! Adjacency and explicit cover of the concrete caterpillar `Cat k l`, and the function `gap`. -/

namespace EveryCaterpillar

open SimpleGraph

variable {k : ℕ} {l : ℕ → ℕ}

/-- Two spine vertices are adjacent when they are consecutive. -/
theorem cat_adj_spine (i j : Fin k) :
    (Cat k l).Adj (.inl i) (.inl j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val := Iff.rfl

/-- A spine vertex is adjacent to its own leaves. -/
theorem cat_adj_leaf (i : Fin k) (x : Σ i : Fin k, Fin (l i)) :
    (Cat k l).Adj (.inl i) (.inr x) ↔ x.1 = i := Iff.rfl

/-- A leaf is adjacent to its own spine vertex. -/
theorem cat_leaf_adj (i : Fin k) (x : Σ i : Fin k, Fin (l i)) :
    (Cat k l).Adj (.inr x) (.inl i) ↔ x.1 = i := Iff.rfl

/-- Two leaves are not adjacent. -/
theorem cat_leaf_leaf (x y : Σ i : Fin k, Fin (l i)) :
    ¬ (Cat k l).Adj (.inr x) (.inr y) := id

/-- A spine vertex is in the cover when its `gap` is even. -/
theorem inl_mem_catCover (i : Fin k) :
    (Sum.inl i : CatVert k l) ∈ catCover k l ↔ Even (gap l i) := by
  simp [catCover]

/-- Leaves are not in the cover. -/
theorem inr_notMem_catCover (x : Σ i : Fin k, Fin (l i)) :
    (Sum.inr x : CatVert k l) ∉ catCover k l := by
  simp [catCover]

/-- A position with a leaf has `gap` zero. -/
theorem gap_of_hairy {i : ℕ} (h : 1 ≤ l i) : gap l i = 0 := by
  cases i with
  | zero => rfl
  | succ i => rw [gap, if_neg (by omega)]

/-- At a position without a leaf `gap` grows by one. -/
theorem gap_succ_of_bald {i : ℕ} (h : l (i + 1) = 0) : gap l (i + 1) = gap l i + 1 := by
  rw [gap, if_pos h]

/-- `gap` is at most the position. -/
theorem gap_le (l : ℕ → ℕ) (i : ℕ) : gap l i ≤ i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => rw [gap]; split <;> omega

/-- Where `gap` is positive, the position has no leaf and the position before has `gap` one less. -/
theorem gap_pos {i : ℕ} (h : 1 ≤ gap l i) :
    ∃ j, i = j + 1 ∧ l i = 0 ∧ gap l i = gap l j + 1 := by
  cases i with
  | zero => exact absurd h (by simp [gap])
  | succ i =>
    have h0 : l (i + 1) = 0 := by
      by_contra hc
      rw [gap_of_hairy (by omega)] at h
      omega
    exact ⟨i, rfl, h0, gap_succ_of_bald h0⟩

/-- Half of `gap` is at most the number of earlier positions with even `gap ≥ 2`. -/
theorem half_gap_le (l : ℕ → ℕ) (i : ℕ) :
    gap l i / 2 ≤ ((Finset.range (i + 1)).filter fun j => 2 ≤ gap l j ∧ Even (gap l j)).card := by
  induction i with
  | zero => simp [gap]
  | succ i ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases h0 : l (i + 1) = 0
    · have e := gap_succ_of_bald h0
      split_ifs with h
      · rw [Finset.card_insert_of_notMem (by simp)]
        omega
      · have : ¬ (2 ≤ gap l (i + 1) ∧ gap l (i + 1) % 2 = 0) := by rwa [← Nat.even_iff]
        omega
    · rw [gap_of_hairy (show 1 ≤ l (i + 1) by omega)]
      simp

/-- Half of `gap` at a spine position is at most `baldCount`. -/
theorem half_gap_le_baldCount (i : Fin k) : gap l i / 2 ≤ baldCount k l := by
  refine (half_gap_le l i).trans ?_
  rw [baldCount]
  refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le (f := Fin.val))
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_range] at hj
  have := i.isLt
  exact Finset.mem_image.2 ⟨⟨j, by omega⟩, by simpa using hj.2, rfl⟩

end EveryCaterpillar
