import Definitions.Def_FMS1_MaxRunningTime
import Definitions.Def_Cycbp_Basic
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

namespace FMS1

open SimpleGraph

theorem maxRunningTime_cycleGraph_eq_maxRunTime (k : ℕ) (hk : 3 ≤ k) (n : ℕ) :
    maxRunningTime (cycleGraph k) n = Cycbp.maxRunTime k n := by sorry

end FMS1
