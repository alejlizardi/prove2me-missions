import Definitions.Def_Cycbp_Sylvester
import Mathlib.Tactic.LinearCombination

namespace Cycbp

theorem not_inSig_Fp {k : ℕ} (hk : 4 ≤ k) (heven : Even k) {X : ℤ}
    (hX : 2 * X = (k : ℤ) ^ 2 - 6 * k + 4) : ¬ InSig k X := by sorry

end Cycbp
