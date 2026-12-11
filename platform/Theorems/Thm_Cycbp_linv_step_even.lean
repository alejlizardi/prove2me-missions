import Definitions.Def_FMS1_Even_Lower_Inv
import Mathlib.Tactic.LinearCombination

namespace Cycbp

theorem linv_step_even {k i : ℕ} (hk : 4 ≤ k) (heven : Even k) (hi : 1 ≤ i) (j : ℕ → ℕ)
    (hj : ∀ t, t + 1 < k → LInv k i (j t) (j (t + 1))) (he : Even (j 0 + j (k - 1))) :
    LInv k (i + 1) (j 0) (j (k - 1)) := by sorry

end Cycbp
