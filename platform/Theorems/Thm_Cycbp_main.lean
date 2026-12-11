import Definitions.Def_Cycbp_Basic

namespace Cycbp

theorem main (k n : ℕ) (hodd : Odd k) (hk : 5 ≤ k) (hkn : k ≤ n) :
    maxRunTime k n = max ((k + 1) / 2) (r n k) := by sorry

end Cycbp
