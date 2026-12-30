import PerryRainbow.Defs.Basic
import RainbowExample.Defs.C0
import RainbowExample.Proofs.LemNowalk
import RainbowExample.Support.TowerFree
import RainbowExample.Support.LogBounds

namespace RainbowExample

open PerryRainbow

theorem thm_eighteen :
    45 ≤ f 18 ∧
    c0 < 45 / (18 * Real.logb 2 18) ∧
    ((0.599531 : ℝ) ≤ 45 / (18 * Real.logb 2 18) ∧
      45 / (18 * Real.logb 2 18) < (0.599532 : ℝ)) ∧
    ((0.580279 : ℝ) ≤ c0 ∧ c0 < (0.580280 : ℝ)) := by
  refine ⟨?_, ?_, ratio_eighteen_bounds, c0_bounds⟩
  · have h := tower_le_f 2 (by norm_num) (lem_nowalk 2 (by norm_num))
    norm_num at h
    exact h
  · have h1 := c0_bounds.2
    have h2 := ratio_eighteen_bounds.1
    norm_num at h1 h2 ⊢
    linarith

end RainbowExample
