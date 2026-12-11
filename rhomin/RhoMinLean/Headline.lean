import RhoMinLean.Main
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace RhoMin

theorem rhoMin_log_bounds (n : ℕ) (hn : 2 ≤ n) :
    Nat.clog 2 (n + 1) ≤ rhoMin n ∧ (rhoMin n : ℝ) ≤ 14 * Real.logb 2 n := by
  refine ⟨clog_le_rhoMin hn, ?_⟩
  obtain ⟨σ, hσ⟩ := upper_bound14 hn
  have h1 : 2 ^ rhoMin n ≤ n ^ 14 :=
    le_trans (Nat.pow_le_pow_right (by decide) (rhoMin_le σ)) hσ
  have h2 : (2 : ℝ) ^ rhoMin n ≤ (n : ℝ) ^ 14 := by exact_mod_cast h1
  have h3 : (rhoMin n : ℝ) ≤ Real.logb 2 ((n : ℝ) ^ 14) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_natCast]
    exact h2
  rw [Real.logb_pow] at h3
  simpa using h3

end RhoMin
