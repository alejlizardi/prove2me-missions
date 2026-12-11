import Definitions.Def_FMS1_Even_Lower_Present

namespace Cycbp

theorem pd_final_adj {k ℓ : ℕ} (hk : 4 ≤ k) (heven : Even k) (hℓ : k ^ 2 ≤ ℓ) :
    (proc k (PD ℓ) (runTime k (PD ℓ))).Adj (pdV ℓ) (pdW ℓ) := by sorry

end Cycbp
