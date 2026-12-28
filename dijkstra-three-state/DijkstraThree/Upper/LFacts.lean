import DijkstraThree.Upper.StartTools

/-! # Facts (L1), (L2), (L3) about `L(n)`, and that it is an integer -/

namespace DijkstraThree.Up

theorem adm_le {n : ℕ} {l : ℚ} (hl : IsL n l) (a : ℤ) (h0 : 0 ≤ a) (h1 : 3 * a + 2 ≤ (n : ℤ))
    (h2 : (2 * a) % 3 = ((n : ℤ) - 1) % 3) : Fh ((n : ℤ) - 1) (2 * a) ≤ l := by
  rw [← F_eq]; exact hl.2 ⟨a, ⟨h0, h1, h2⟩, rfl⟩

/-- (L1), with (L2): for `n ≥ 71`, `F(n,a) ≤ L(n)` for every integer `a` with `2a = n - 1 (mod 3)`, also
outside the range of the maximum; and `F(n,0) ≤ L(n)`. -/
theorem up_L1 (n : ℕ) (hn : 71 ≤ n) (l : ℚ) (hl : IsL n l) :
    (∀ A : ℤ, A % 2 = 0 → A % 3 = ((n : ℤ) - 1) % 3 → Fh ((n : ℤ) - 1) A ≤ l) ∧
      Fh ((n : ℤ) - 1) 0 ≤ l := by
  have hn' : (71 : ℚ) ≤ n := by exact_mod_cast hn
  have h0 : Fh ((n : ℤ) - 1) 0 ≤ l := by
    have h : ((2 * 0 : ℤ) % 3 = ((n : ℤ) - 1) % 3) ∨ ((2 * 1 : ℤ) % 3 = ((n : ℤ) - 1) % 3) ∨
        ((2 * 2 : ℤ) % 3 = ((n : ℤ) - 1) % 3) := by omega
    rcases h with h | h | h
    · simpa using adm_le hl 0 (by omega) (by omega) h
    · refine le_trans ?_ (adm_le hl 1 (by omega) (by omega) h)
      unfold Fh; push_cast; linarith
    · refine le_trans ?_ (adm_le hl 2 (by omega) (by omega) h)
      unfold Fh; push_cast; linarith
  refine ⟨fun A h2 h3 => ?_, h0⟩
  obtain ⟨a, rfl⟩ : ∃ a, A = 2 * a := ⟨A / 2, by omega⟩
  by_cases h4 : 0 ≤ a
  · by_cases h5 : 3 * a + 2 ≤ (n : ℤ)
    · exact adm_le hl a h4 h5 h3
    · refine le_trans ?_ h0
      have h6 : (n : ℚ) ≤ 3 * a + 1 := by exact_mod_cast (by omega : (n : ℤ) ≤ 3 * a + 1)
      unfold Fh; push_cast; nlinarith
  · refine le_trans ?_ h0
    have h6 : (a : ℚ) ≤ 0 := by exact_mod_cast (by omega : a ≤ 0)
    unfold Fh; push_cast; nlinarith

/-- (L3): `L(n) ≥ F(n,0) + (2n+17)^2/504 - 63/8` for `n ≥ 71`. -/
theorem up_L3 (n : ℕ) (hn : 71 ≤ n) (l : ℚ) (hl : IsL n l) :
    Fh ((n : ℤ) - 1) 0 + (2 * (n : ℚ) + 17) ^ 2 / 504 - 63 / 8 ≤ l := by
  obtain ⟨a, h1, h2, h3⟩ : ∃ a : ℤ, 2 * (n : ℤ) + 17 - 63 ≤ 42 * a ∧ 42 * a ≤ 2 * (n : ℤ) + 17 + 63 ∧
      (2 * a) % 3 = ((n : ℤ) - 1) % 3 :=
    ⟨(2 * (n : ℤ) + 80) / 42 - ((2 * (n : ℤ) + 80) / 42 - 2 * ((n : ℤ) - 1)) % 3,
      by omega, by omega, by omega⟩
  refine le_trans ?_ (adm_le hl a (by omega) (by omega) h3)
  have h1' : 2 * (n : ℚ) + 17 - 63 ≤ 42 * a := by exact_mod_cast h1
  have h2' : 42 * (a : ℚ) ≤ 2 * n + 17 + 63 := by exact_mod_cast h2
  unfold Fh; push_cast
  nlinarith [mul_nonneg (sub_nonneg.2 h1') (sub_nonneg.2 h2')]

/-- `L(n)` is an integer. -/
theorem up_isL_int (n : ℕ) (l : ℚ) (hl : IsL n l) : ∃ z : ℤ, l = z := by
  obtain ⟨⟨a, ⟨-, -, h⟩, rfl⟩, -⟩ := hl
  obtain ⟨k, hk⟩ : ∃ k : ℤ, (n : ℤ) = 2 * a + 1 + 3 * k :=
    ⟨((n : ℤ) - 1 - 2 * a) / 3, by unfold Int.ModEq at h; omega⟩
  obtain ⟨A, hA⟩ := Int.even_mul_succ_self a
  obtain ⟨K, hK⟩ := Int.even_mul_succ_self k
  refine ⟨9 * A + 33 * K + 23 * a * k - 3 * a - 19 * k - 4, ?_⟩
  have hA' : (a : ℚ) * (a + 1) = A + A := by exact_mod_cast hA
  have hK' : (k : ℚ) * (k + 1) = K + K := by exact_mod_cast hK
  have hn : (n : ℚ) = 2 * a + 1 + 3 * k := by exact_mod_cast hk
  unfold F; rw [hn]; push_cast; linarith

end DijkstraThree.Up
