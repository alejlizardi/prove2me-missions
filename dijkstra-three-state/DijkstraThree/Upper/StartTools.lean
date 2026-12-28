import DijkstraThree.Upper.Defs
import DijkstraThree.Pot.Tools

/-!
# Tools for the start (Section 7): `gBase` by the parity of `τ`, and the integer forms of the bounds
-/

namespace DijkstraThree.Up

theorem tau_vals : tau .L 0 = 0 ∧ tau .L 1 = 2 ∧ tau .L 2 = 1 ∧ tau .R 0 = 1 ∧ tau .R 1 = 3 ∧
    tau .R 2 = 2 := by decide

theorem Fh_neg (N A : ℤ) (hN : 0 ≤ N) (hA : A ≤ 0) :
    Fh N A + 3 * ((A : ℚ) / 2) * ((A : ℚ) / 2 - 1) ≤ Fh N 0 := by
  have h1 : (0 : ℚ) ≤ N := by exact_mod_cast hN
  have h2 : (A : ℚ) ≤ 0 := by exact_mod_cast hA
  unfold Fh; push_cast; nlinarith [mul_nonneg h1 (neg_nonneg.2 h2), sq_nonneg (A : ℚ)]

theorem gBase_even (N τ A : ℤ) (h0 : 0 ≤ τ) (h3 : τ ≤ 3) (h2 : τ % 2 = 0) (hA : A ≤ 2 * N - 2 - τ) :
    gBase N τ A ≤ Fh N A + 3 * ((A : ℚ) / 2) * ((A : ℚ) / 2 - 1) := by
  have hA' : (A : ℚ) ≤ 2 * N - 2 - τ := by exact_mod_cast hA
  obtain rfl | rfl : τ = 0 ∨ τ = 2 := by omega
  · unfold gBase; norm_num [Pot.par, k0]
  · unfold gBase; norm_num [Pot.par, k0] at hA' ⊢; linarith

theorem gBase_odd (N τ A : ℤ) (h0 : 0 ≤ τ) (h3 : τ ≤ 3) (h2 : τ % 2 = 1) (hA : A ≤ 2 * N - 2 - τ) :
    gBase N τ A ≤ Fh N A + 3 * ((A : ℚ) / 2) * ((A : ℚ) / 2 - 1) + 3 / 4
      - 1 / 2 * ((N : ℚ) - (A : ℚ) / 2 - 1 / 2) + 1 / 8 := by
  have hA' : (A : ℚ) ≤ 2 * N - 2 - τ := by exact_mod_cast hA
  obtain rfl | rfl : τ = 1 ∨ τ = 3 := by omega
  · unfold gBase; norm_num [Pot.par, k0]
  · unfold gBase; norm_num [Pot.par, k0] at hA' ⊢; linarith

theorem F_eq (n : ℕ) (a : ℤ) : F n a = Fh ((n : ℤ) - 1) (2 * a) := by
  unfold F Fh; push_cast; ring

theorem max_scale {x y x' y' : ℚ} (h1 : x' = 1800 * x) (h2 : y' = 1800 * y) :
    max x' y' = 1800 * max x y := by
  rw [h1, h2, mul_max_of_nonneg _ _ (by norm_num : (0 : ℚ) ≤ 1800)]

theorem iBase_eq (N τ A : ℤ) (h0 : 0 ≤ τ) (h3 : τ ≤ 3) : (iBase N τ A : ℚ) = 1800 * gBase N τ A := by
  unfold iBase gBase Fh
  interval_cases τ <;> norm_num [Pot.par, k0] <;> ring

theorem iF_eq (n : ℕ) (a : ℤ) : (iF ((n : ℤ) - 1) a : ℚ) = 6 * F n a := by
  unfold iF F; push_cast; ring

theorem i0_eq (N τ A : ℤ) (h0 : 0 ≤ τ) (h3 : τ ≤ 3) : (i0 N τ A : ℚ) = 1800 * g0 N τ A := by
  unfold i0 g0
  rw [mul_sub (1800 : ℚ), ← iBase_eq N τ A h0 h3]
  push_cast
  congr 1
  split_ifs with h1 h2
  · refine max_scale (by norm_num) ?_
    rw [Pot.par, if_pos h2]; ring
  · refine max_scale (by norm_num) ?_
    rw [Pot.par, if_neg h2]; ring
  · norm_num

theorem i1_eq (β : ℚ) (b N τ A : ℤ) (hb : (b : ℚ) = 100 * β) (h0 : 0 ≤ τ) (h3 : τ ≤ 3) :
    (i1 b N τ A : ℚ) = 1800 * g1 β N τ A := by
  unfold i1 g1
  rw [mul_sub (1800 : ℚ), mul_sub (1800 : ℚ), ← iBase_eq N τ A h0 h3]
  push_cast
  rw [hb]
  rcases Pot.parity β τ with ⟨h2, -, hp, hk, -, hl, -⟩ | ⟨h2, -, hp, hk, -, hl, -⟩ <;>
    rw [hp, hk, hl, h2]
  · congr 1
    · congr 1
      by_cases hA : 4 ≤ A
      · rw [if_pos hA, if_pos hA]
        exact max_scale (by norm_num) (by norm_num <;> ring)
      · rw [if_neg hA, if_neg hA]; norm_num
    · exact max_scale (by norm_num <;> ring) (by norm_num <;> ring)
  · congr 1
    · congr 1
      by_cases hA : 4 ≤ A
      · rw [if_pos hA, if_pos hA]
        exact max_scale (by norm_num) (by norm_num <;> ring)
      · rw [if_neg hA, if_neg hA]; norm_num
    · exact max_scale (by norm_num <;> ring) (by norm_num <;> ring)

theorem iC_eq (N τ A : ℤ) (h0 : 0 ≤ τ) (h3 : τ ≤ 3) : (iC N τ A : ℚ) = 1800 * gC N τ A := by
  unfold iC gC
  rw [mul_sub (1800 : ℚ), ← iBase_eq N τ A h0 h3]
  have h : max (3 * (A : ℚ) - 2 * N) 0 = 6 * max ((A : ℚ) / 2 - (N : ℚ) / 3) 0 := by
    rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℚ) ≤ 6)]; congr 1 <;> ring
  push_cast
  rw [h]; ring

end DijkstraThree.Up
