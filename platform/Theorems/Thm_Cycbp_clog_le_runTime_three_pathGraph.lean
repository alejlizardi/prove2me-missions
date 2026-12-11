import Definitions.Def_Cycbp_Basic
import Mathlib

namespace Cycbp

open SimpleGraph

theorem clog_le_runTime_three_pathGraph (n : ℕ) :
    Nat.clog 2 (n - 1) ≤ runTime 3 (pathGraph n) := by sorry

end Cycbp
