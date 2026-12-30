import Definitions.Def_PerryRainbow_Basic
import Definitions.Def_RainbowExample_C0
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Set.Card
import Mathlib.Order.Lattice.Nat
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.EReal.Basic
import Mathlib.Order.LiminfLimsup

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
    ((0.580279 : ℝ) ≤ c0 ∧ c0 < (0.580280 : ℝ)) := by sorry

end RainbowExample
