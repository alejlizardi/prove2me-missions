import PerryRainbow.Defs.Basic
import RainbowExample.Defs.C0
import Mathlib.Data.EReal.Basic
import Mathlib.Order.LiminfLimsup
import RainbowExample.Proofs.LemNowalk
import RainbowExample.Support.TowerFree
import RainbowExample.Support.LogBounds

namespace RainbowExample

open PerryRainbow Filter

theorem thm_towers :
    (∀ j : ℕ, 1 ≤ j → (2 * j + 1) * 3 ^ j ≤ f (2 * 3 ^ j)) ∧
    ((1 / Real.logb 2 3 : ℝ) : EReal) ≤
      limsup (fun j : ℕ => (((f (2 * 3 ^ j) : ℝ) /
        (((2 * 3 ^ j : ℕ) : ℝ) * Real.logb 2 ((2 * 3 ^ j : ℕ) : ℝ)) : ℝ) : EReal)) atTop ∧
    ((1 / Real.logb 2 3 : ℝ) : EReal) ≤
      limsup (fun n : ℕ => (((f n : ℝ) / ((n : ℝ) * Real.logb 2 (n : ℝ)) : ℝ) : EReal)) atTop ∧
    c0 < 1 / Real.logb 2 3 ∧
    ((0.630929 : ℝ) ≤ 1 / Real.logb 2 3 ∧ 1 / Real.logb 2 3 < (0.630930 : ℝ)) ∧
    ((0.580279 : ℝ) ≤ c0 ∧ c0 < (0.580280 : ℝ)) := by
  have hf : ∀ j : ℕ, 1 ≤ j → (2 * j + 1) * 3 ^ j ≤ f (2 * 3 ^ j) :=
    fun j hj => tower_le_f j hj (lem_nowalk j hj)
  have h1 : ((1 / Real.logb 2 3 : ℝ) : EReal) ≤
      limsup (fun j : ℕ => (((f (2 * 3 ^ j) : ℝ) /
        (((2 * 3 ^ j : ℕ) : ℝ) * Real.logb 2 ((2 * 3 ^ j : ℕ) : ℝ)) : ℝ) : EReal)) atTop := by
    have ht := (continuous_coe_real_ereal.tendsto _).comp lem_count.2.2.1
    rw [← ht.limsup_eq]
    refine limsup_le_limsup ?_
    filter_upwards [eventually_ge_atTop 1] with j hj
    have hr := (lem_count.1 j hj).2.2
    simp only [Function.comp_apply]
    rw [EReal.coe_le_coe_iff, ← hr]
    push_cast
    have hle : (2 * (j : ℝ) + 1) * 3 ^ j ≤ (f (2 * 3 ^ j) : ℝ) := by exact_mod_cast hf j hj
    have hlog : 0 ≤ Real.logb 2 (2 * (3 : ℝ) ^ j) := by
      refine Real.logb_nonneg (by norm_num) ?_
      have : (1 : ℝ) ≤ 3 ^ j := one_le_pow₀ (by norm_num)
      linarith
    exact div_le_div_of_nonneg_right hle (by positivity)
  refine ⟨hf, h1, ?_, ?_, inv_log_bounds, c0_bounds⟩
  · have ht : Tendsto (fun j : ℕ => 2 * 3 ^ j) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < 3)).const_mul_atTop' (by norm_num)
    exact h1.trans (limsup_le_limsup_of_le (u := fun n : ℕ =>
      (((f n : ℝ) / ((n : ℝ) * Real.logb 2 (n : ℝ)) : ℝ) : EReal)) ht)
  · have h2 := c0_bounds.2
    have h3 := inv_log_bounds.1
    norm_num at h2 h3 ⊢
    linarith

end RainbowExample
