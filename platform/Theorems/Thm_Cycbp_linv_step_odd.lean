import Definitions.Def_FMS1_Even_Lower_StepOdd

namespace Cycbp

namespace StepOdd

end StepOdd

open StepOdd in
theorem linv_step_odd {k i : ℕ} (hk : 4 ≤ k) (heven : Even k) (hi : 2 ≤ i) (j : ℕ → ℕ)
    (hj : ∀ t, t + 1 < k → LInv k i (j t) (j (t + 1))) (ho : ¬ Even (j 0 + j (k - 1))) :
    LInv k (i + 1) (j 0) (j (k - 1)) := by sorry

end Cycbp
