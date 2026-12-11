import Definitions.Def_Cycbp_Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace Cycbp

open SimpleGraph

theorem main_four_logb (n : ℕ) (hn : 5 ≤ n) :
    maxRunTime 4 n = ⌈Real.logb 3 (2 * (n : ℝ) - 4)⌉₊ := by sorry

end Cycbp
