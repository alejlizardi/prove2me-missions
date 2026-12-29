import EveryCaterpillar.Defs.Cat
import EveryCaterpillar.Support.CatGraph

namespace EveryCaterpillar

open SimpleGraph

/-- The explicit cover of a caterpillar. Let the first and the last of the `k ≥ 2` spine vertices have a
leaf. The spine vertices with even distance back to the last hairy one, with `1 +` half of that
distance as rank, form a ranked cover of `Cat k l`. All ranks are at most `k / 2` (rounded down), and
at most `1 +` the number of cover vertices without a leaf. -/
theorem lem_cat_cover (k : ℕ) (l : ℕ → ℕ) (hk : 2 ≤ k) (h0 : 1 ≤ l 0) (h1 : 1 ≤ l (k - 1)) :
    IsRankedCover (Cat k l) (catCover k l) (catRank l) ∧
    ∀ u ∈ catCover k l, catRank l u ≤ k / 2 ∧ catRank l u ≤ 1 + baldCount k l := by
  have hlast : gap l (k - 1) = 0 := gap_of_hairy h1
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro a b hab
    simp only [Finset.mem_coe]
    have key : ∀ i j : Fin k, i.val + 1 = j.val → Even (gap l i) ∨ Even (gap l j) := by
      intro i j h
      rw [← h]
      by_cases h0 : l (i.val + 1) = 0
      · rw [gap_succ_of_bald h0, Nat.even_iff, Nat.even_iff]
        omega
      · right
        rw [gap_of_hairy (by omega)]
        exact Even.zero
    have leaf : ∀ x : (Σ i : Fin k, Fin (l i)), Even (gap l x.1) := by
      intro x
      have := x.2.isLt
      rw [gap_of_hairy (by omega)]
      exact Even.zero
    rcases a with i | x <;> rcases b with j | y
    · rw [inl_mem_catCover, inl_mem_catCover]
      rcases (cat_adj_spine i j).1 hab with h | h
      · exact key i j h
      · exact (key j i h).symm
    · left
      rw [inl_mem_catCover, ← (cat_adj_leaf i y).1 hab]
      exact leaf y
    · right
      rw [inl_mem_catCover, ← (cat_leaf_adj j x).1 hab]
      exact leaf x
    · exact absurd hab (cat_leaf_leaf x y)
  · rintro (i | x) hu
    · exact Nat.le_add_right 1 _
    · exact absurd hu (inr_notMem_catCover x)
  · rintro (i | x) hu
    · rw [inl_mem_catCover, Nat.even_iff] at hu
      by_cases hg : gap l i = 0
      · have hl : 1 ≤ l i := by
          rcases i with ⟨i, hi⟩
          cases i with
          | zero => exact h0
          | succ i =>
            by_contra hc
            have := gap_succ_of_bald (l := l) (i := i) (by simp only at hc; omega)
            simp only at hg
            omega
        refine ⟨.inr ⟨i, ⟨0, hl⟩⟩, inr_notMem_catCover _, (cat_adj_leaf _ _).2 rfl, ?_⟩
        rintro (c | c) hc hne
        · exact absurd (congrArg Sum.inl ((cat_leaf_adj _ _).1 hc).symm) hne
        · exact absurd hc (cat_leaf_leaf _ _)
      · obtain ⟨j, hj, -, hgj⟩ := gap_pos (l := l) (i := i) (by omega)
        obtain ⟨m, hm, hlj, hgm⟩ := gap_pos (l := l) (i := j) (by omega)
        have hi := i.isLt
        refine ⟨.inl ⟨j, by omega⟩, ?_, (cat_adj_spine _ _).2 (Or.inr hj.symm), ?_⟩
        · rw [inl_mem_catCover, Nat.even_iff]
          simp only
          omega
        · rintro (c | c) hc hne
          · have hcm : c.val = m := by
              rcases (cat_adj_spine _ _).1 hc with h | h
              · exact absurd (congrArg Sum.inl (Fin.ext (by simp only at h; omega))) hne
              · simp only at h
                omega
            change 1 + gap l c / 2 < 1 + gap l i / 2
            rw [hcm]
            omega
          · have h := (cat_adj_leaf _ _).1 hc
            have h2 : 1 ≤ l c.1 := Nat.lt_of_le_of_lt (Nat.zero_le _) c.2.isLt
            rw [h] at h2
            simp only at h2
            omega
    · exact absurd hu (inr_notMem_catCover x)
  · rintro (i | x) hu
    · have hb := half_gap_le_baldCount (l := l) i
      have hle := gap_le l i
      have hi := i.isLt
      change 1 + gap l i / 2 ≤ k / 2 ∧ 1 + gap l i / 2 ≤ 1 + baldCount k l
      refine ⟨?_, by omega⟩
      by_cases h : i.val = k - 1
      · rw [h, hlast]
        omega
      · omega
    · exact absurd hu (inr_notMem_catCover x)

end EveryCaterpillar
