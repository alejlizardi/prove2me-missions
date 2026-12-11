import FMS1.Cycbp.Sylvester
import FMS1.Support.Even.Upper.SigEven

/-!
# Proof of `evl.inSig_of_gt_even`: every even integer `X > F'(k−2,k)` lies in `Σ` (even `k`)
-/

namespace Cycbp

theorem inSig_of_gt_even {k : ℕ} (hk : 4 ≤ k) (heven : Even k) {X : ℤ} (hXe : Even X)
    (hX : (k : ℤ) ^ 2 - 6 * k + 4 < 2 * X) : InSig k X := by
  exact inSig_of_even_gt hk heven hXe hX

end Cycbp
