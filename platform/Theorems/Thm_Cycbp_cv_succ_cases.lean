import Definitions.Def_Cycbp_ChordBase

namespace Cycbp

universe u

theorem cv_succ_cases {k : ℕ} (hk : 0 < k) (x : ℤ) :
    (cv hk (x + 1)).val = (cv hk x).val + 1 ∨ ((cv hk x).val = k - 1 ∧ (cv hk (x + 1)).val = 0) := by sorry

end Cycbp
