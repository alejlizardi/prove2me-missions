import DijkstraThree.Upper.StartTools

namespace DijkstraThree.Up

theorem bOf_eq (n : ℕ) : (bOf n : ℚ) = 100 * betaOf n := by
  unfold bOf betaOf; split_ifs <;> norm_num

/-- What the check says: all bounds of `up_start_le` are less than `F(n,a*) + 1`. -/
theorem up_startOk_spec (n : ℕ) (h : startOk n = true) :
    Fh ((n : ℤ) - 1) 0 < F n (aStar n) + 1 ∧
      ∀ τ A : ℤ, Occ ((n : ℤ) - 1) τ A →
        g0 ((n : ℤ) - 1) τ A < F n (aStar n) + 1 ∧ g1 (betaOf n) ((n : ℤ) - 1) τ A < F n (aStar n) + 1 ∧
          gC ((n : ℤ) - 1) τ A < F n (aStar n) + 1 := by
  unfold startOk at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨h0, h1⟩ := h
  have key : ∀ (x : ℤ) (y : ℚ), (x : ℚ) = 1800 * y → x < 300 * iF ((n : ℤ) - 1) (aStar n) + 1800 →
      y < F n (aStar n) + 1 := by
    intro x y h2 h3
    have h4 : (x : ℚ) < 300 * iF ((n : ℤ) - 1) (aStar n) + 1800 := by exact_mod_cast h3
    rw [h2, iF_eq] at h4; linarith
  refine ⟨key _ _ ?_ h0, ?_⟩
  · push_cast
    rw [iF_eq, F_eq]; norm_num; ring
  · rintro τ A ⟨a0, a1, a2, a3, a4, a5⟩
    have h2 := h1 τ.toNat (by omega) (A + 2 * ((n : ℤ) - 1) + 3).toNat (by omega)
    rw [Int.toNat_of_nonneg a0, Int.toNat_of_nonneg (by omega),
      show A + 2 * ((n : ℤ) - 1) + 3 - 2 * ((n : ℤ) - 1) - 3 = A by ring] at h2
    rcases h2 with h2 | ⟨⟨h2, h3⟩, h4⟩
    · exfalso
      revert h2
      simp [a2, a3, a5]
    · exact ⟨key _ _ (i0_eq _ _ _ a0 a1) h2, key _ _ (i1_eq _ _ _ _ _ (bOf_eq n) a0 a1) h3,
        key _ _ (iC_eq _ _ _ a0 a1) h4⟩

end DijkstraThree.Up
