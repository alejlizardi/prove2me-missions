import Definitions.Def_Cycbp_Basic

namespace Cycbp

theorem maxRunTime_ge {k n : ℕ} (hk5 : 5 ≤ k) (hodd : Odd k) (hkn : k ≤ n) :
    max ((k + 1) / 2) (r n k) ≤ maxRunTime k n := by sorry

end Cycbp
