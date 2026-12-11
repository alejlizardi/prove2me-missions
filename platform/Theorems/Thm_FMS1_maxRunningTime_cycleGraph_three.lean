import Definitions.Def_FMS1_MaxRunningTime
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.Floor.Ring

namespace FMS1

open SimpleGraph

theorem maxRunningTime_cycleGraph_three :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (maxRunningTime (cycleGraph 3) n : ℤ) =
        ⌈Real.logb (((3 : ℕ) : ℝ) - 1)
          ((n : ℝ) + ((3 : ℕ) : ℝ) ^ 2 - 4 * ((3 : ℕ) : ℝ) + 2)⌉ := by sorry

end FMS1
