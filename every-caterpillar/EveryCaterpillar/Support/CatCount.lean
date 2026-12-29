import EveryCaterpillar.Support.CatExits
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Counting for the caterpillar `Cat k l` when it is not in case H: hairy positions, exits. -/

namespace EveryCaterpillar

open SimpleGraph

variable {k : ℕ} {l : ℕ → ℕ}

/-- The number of spine positions with a leaf. -/
def hairyCount (k : ℕ) (l : ℕ → ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin k => 1 ≤ l i).card

/-- A set of positions with leaves has at most `hairyCount` elements. -/
theorem card_le_hairyCount (S : Finset ℕ) (hS : ∀ i ∈ S, i < k ∧ 1 ≤ l i) :
    S.card ≤ hairyCount k l := by
  refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le (f := Fin.val))
  intro i hi
  obtain ⟨h1, h2⟩ := hS i hi
  exact Finset.mem_image.2 ⟨⟨i, h1⟩, by simpa using h2, rfl⟩

/-- Every cover vertex is a spine vertex with even `gap`. -/
theorem exists_of_mem_catCover {u : CatVert k l} (hu : u ∈ catCover k l) :
    ∃ i : Fin k, u = .inl i ∧ Even (gap l i) := by
  rcases u with i | x
  · exact ⟨i, rfl, (inl_mem_catCover i).1 hu⟩
  · exact absurd hu (inr_notMem_catCover x)

/-- A cover vertex has a leaf, or its `gap` is at least two. -/
theorem hairy_or_two_le (h0 : 1 ≤ l 0) {i : ℕ} (he : Even (gap l i)) : 1 ≤ l i ∨ 2 ≤ gap l i := by
  rw [Nat.even_iff] at he
  by_cases h : gap l i = 0
  · exact Or.inl (hairy_of_gap h0 h)
  · right
    omega

/-- Not in case H, a cover vertex with a neighbour in the cover has a leaf. -/
theorem hairy_of_cover_adj (h0 : 1 ≤ l 0) (h1 : 1 ≤ l (k - 1)) (hH : ¬ CaseH k l) {i : Fin k}
    {v : CatVert k l} (hi : Even (gap l i)) (hv : v ∈ catCover k l) (h : (Cat k l).Adj (.inl i) v) :
    1 ≤ l i := by
  rcases hairy_or_two_le h0 hi with h' | h'
  · exact h'
  · exact absurd h ((bald_exits h1 hH i h' hi).1 v hv)

/-- Not in case H, the exits number at least three for each position with a leaf and two for each cover
vertex without. -/
theorem sum_exits_ge (h1 : 1 ≤ l (k - 1)) (hH : ¬ CaseH k l) :
    3 * hairyCount k l + 2 * baldCount k l ≤
      ∑ u ∈ catCover k l, (exits (Cat k l) (catCover k l) u).card := by
  have hd : Disjoint (Finset.univ.filter fun i : Fin k => 1 ≤ l i)
      (Finset.univ.filter fun i : Fin k => 2 ≤ gap l i ∧ Even (gap l i)) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    rw [Finset.mem_filter] at hi hj
    have := gap_of_hairy hi.2
    omega
  have hsub : (Finset.univ.filter fun i : Fin k => 1 ≤ l i).disjUnion
      (Finset.univ.filter fun i : Fin k => 2 ≤ gap l i ∧ Even (gap l i)) hd ⊆
      Finset.univ.filter fun i : Fin k => Even (gap l i) := by
    intro i hi
    rw [Finset.mem_disjUnion, Finset.mem_filter, Finset.mem_filter] at hi
    rw [Finset.mem_filter]
    rcases hi with h | h
    · rw [gap_of_hairy h.2]
      exact ⟨Finset.mem_univ _, Even.zero⟩
    · exact ⟨Finset.mem_univ _, h.2.2⟩
  have hs : ∑ u ∈ catCover k l, (exits (Cat k l) (catCover k l) u).card =
      ∑ i ∈ Finset.univ.filter (fun i : Fin k => Even (gap l i)),
        (exits (Cat k l) (catCover k l) (.inl i)).card := by
    conv_lhs => rw [catCover, Finset.sum_map]
    rfl
  rw [hs]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset hsub)
  rw [Finset.sum_disjUnion, hairyCount, baldCount]
  refine Nat.add_le_add ?_ ?_
  · rw [mul_comm, ← smul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ fun i hi => three_le_exits hH i (Finset.mem_filter.1 hi).2
  · rw [mul_comm, ← smul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun i hi => ?_
    have h := (Finset.mem_filter.1 hi).2
    exact (bald_exits h1 hH i h.1 h.2).2.ge

end EveryCaterpillar
