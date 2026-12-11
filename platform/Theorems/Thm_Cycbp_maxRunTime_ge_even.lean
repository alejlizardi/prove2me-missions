import Definitions.Def_FMS1_Even_RE

namespace Cycbp

open SimpleGraph

theorem maxRunTime_ge_even {k n : ℕ} (hk : 6 ≤ k) (heven : Even k) (hkn : k ≤ n) :
    max (k / 2 + 1) (rE n k) ≤ maxRunTime k n := by sorry

end Cycbp
