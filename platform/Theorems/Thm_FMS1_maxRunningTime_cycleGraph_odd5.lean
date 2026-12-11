import Definitions.Def_FMS1_MaxRunningTime
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.Floor.Ring

namespace FMS1

open SimpleGraph

theorem maxRunningTime_cycleGraph_odd5 (k : ℕ) (hodd : Odd k) (hk : 5 ≤ k) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (maxRunningTime (cycleGraph k) n : ℤ) =
        ⌈Real.logb ((k : ℝ) - 1) ((n : ℝ) + (k : ℝ) ^ 2 - 4 * (k : ℝ) + 2)⌉ := by sorry

end FMS1
