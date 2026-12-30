import Definitions.Def_PerryRainbow_Basic
import Definitions.Def_RainbowExample_C0
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Set.Card
import Mathlib.Order.Lattice.Nat
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace RainbowExample

open PerryRainbow

theorem thm_eighteen :
    45 ≤ f 18 ∧
    c0 < 45 / (18 * Real.logb 2 18) ∧
    ((0.599531 : ℝ) ≤ 45 / (18 * Real.logb 2 18) ∧
      45 / (18 * Real.logb 2 18) < (0.599532 : ℝ)) ∧
    ((0.580279 : ℝ) ≤ c0 ∧ c0 < (0.580280 : ℝ)) := by sorry

end RainbowExample
