import RainbowExample.Defs.C0
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic

namespace RainbowExample

set_option exponentiation.threshold 4000 in
/-- `1054/665 < log2 3 < 3647/2301`. -/
theorem log_bounds_fine : (1054 / 665 : ℝ) < Real.logb 2 3 ∧ Real.logb 2 3 < 3647 / 2301 := by
  have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have a : Real.log ((2 : ℝ) ^ 1054) < Real.log ((3 : ℝ) ^ 665) :=
    Real.log_lt_log (by positivity) (by norm_num)
  have b : Real.log ((3 : ℝ) ^ 2301) < Real.log ((2 : ℝ) ^ 3647) :=
    Real.log_lt_log (by positivity) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at a b
  push_cast at a b
  rw [Real.logb, lt_div_iff₀ h2, div_lt_iff₀ h2]
  constructor <;> linarith

/-- `log2 6 = 1 + log2 3`. -/
theorem logb_six : Real.logb 2 6 = 1 + Real.logb 2 3 := by
  rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.logb_mul (by norm_num) (by norm_num),
    Real.logb_self_eq_one (by norm_num)]

/-- `log2 18 = 1 + 2 log2 3`. -/
theorem logb_eighteen : Real.logb 2 18 = 1 + 2 * Real.logb 2 3 := by
  rw [show (18 : ℝ) = 2 * 3 ^ 2 by norm_num, Real.logb_mul (by norm_num) (by norm_num),
    Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  norm_num

/-- The decimals of `c0`. -/
theorem c0_bounds : (0.580279 : ℝ) ≤ c0 ∧ c0 < (0.580280 : ℝ) := by
  obtain ⟨hl, hu⟩ := log_bounds_fine
  rw [c0, logb_six]
  have h : (0 : ℝ) < 2 * (1 + Real.logb 2 3) := by linarith
  rw [le_div_iff₀ h, div_lt_iff₀ h]
  constructor <;> linarith

/-- The decimals of `1 / log2 3`. -/
theorem inv_log_bounds :
    (0.630929 : ℝ) ≤ 1 / Real.logb 2 3 ∧ 1 / Real.logb 2 3 < (0.630930 : ℝ) := by
  obtain ⟨hl, hu⟩ := log_bounds_fine
  have h : (0 : ℝ) < Real.logb 2 3 := by linarith
  rw [le_div_iff₀ h, div_lt_iff₀ h]
  constructor <;> linarith

/-- The decimals of `45 / (18 log2 18)`. -/
theorem ratio_eighteen_bounds : (0.599531 : ℝ) ≤ 45 / (18 * Real.logb 2 18) ∧
    45 / (18 * Real.logb 2 18) < (0.599532 : ℝ) := by
  obtain ⟨hl, hu⟩ := log_bounds_fine
  rw [logb_eighteen]
  have h : (0 : ℝ) < 18 * (1 + 2 * Real.logb 2 3) := by linarith
  rw [le_div_iff₀ h, div_lt_iff₀ h]
  constructor <;> linarith

end RainbowExample
