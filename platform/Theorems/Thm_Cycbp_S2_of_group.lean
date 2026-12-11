import Definitions.Def_Cycbp_PathRound
import Mathlib.Tactic.LinearCombination

namespace Cycbp

open SimpleGraph

theorem S2_of_group {k e a c : ℕ} (hk5 : 5 ≤ k) (hac : a + c ≤ k - 2)
    (he : e + a * (k - 2) + c * k = (k - 1) ^ 2) : S2 k e := by sorry

end Cycbp
