import FMS1.Support.Even.Lower.Absent
import FMS1.Support.Even.Lower.Present
import FMS1.Cycbp.LemmaC

/-!
# Support `evl.pd_runtime`: `r ≤ τ_k(P^Δ)` when `2ℓ + k² = (k−1)^(r−1) + 5k − 5`, `ℓ ≥ k²`, `r ≥ 2`

From `pd_absent` (absent at time `r − 1`), `pd_final_adj` (present at the running time) and
`lt_runTime_of_adj` (FMS1.Cycbp.LemmaC).
-/

namespace Cycbp

theorem pd_runTime_ge {k ℓ r : ℕ} (hk : 4 ≤ k) (heven : Even k) (hℓ : k ^ 2 ≤ ℓ) (hr : 2 ≤ r)
    (harith : 2 * ℓ + k ^ 2 = (k - 1) ^ (r - 1) + 5 * k - 5) :
    r ≤ runTime k (PD ℓ) := by
  have hk2 : k ≤ k ^ 2 := by nlinarith
  have hA := pd_absent hk heven (by omega) hr harith
  have hP := pd_final_adj hk heven hℓ
  have := lt_runTime_of_adj hA hP
  omega

end Cycbp
