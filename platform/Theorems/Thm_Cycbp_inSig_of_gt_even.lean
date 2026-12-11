import Definitions.Def_Cycbp_Sylvester

namespace Cycbp

theorem inSig_of_gt_even {k : ℕ} (hk : 4 ≤ k) (heven : Even k) {X : ℤ} (hXe : Even X)
    (hX : (k : ℤ) ^ 2 - 6 * k + 4 < 2 * X) : InSig k X := by sorry

end Cycbp
