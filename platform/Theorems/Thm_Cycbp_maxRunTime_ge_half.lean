import Definitions.Def_Cycbp_Basic

namespace Cycbp

open SimpleGraph

variable {k : ℕ}

theorem maxRunTime_ge_half {n : ℕ} (hk : 6 ≤ k) (hke : k % 2 = 0) (hkn : k ≤ n) :
    k / 2 + 1 ≤ maxRunTime k n := by sorry

end Cycbp
