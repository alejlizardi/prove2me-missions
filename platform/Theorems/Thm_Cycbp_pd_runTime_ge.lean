import Definitions.Def_FMS1_Even_Lower_PD

namespace Cycbp

theorem pd_runTime_ge {k ℓ r : ℕ} (hk : 4 ≤ k) (heven : Even k) (hℓ : k ^ 2 ≤ ℓ) (hr : 2 ≤ r)
    (harith : 2 * ℓ + k ^ 2 = (k - 1) ^ (r - 1) + 5 * k - 5) :
    r ≤ runTime k (PD ℓ) := by sorry

end Cycbp
