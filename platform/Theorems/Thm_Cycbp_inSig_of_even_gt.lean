import Definitions.Def_Cycbp_Sylvester
import Mathlib.Tactic.LinearCombination

namespace Cycbp

theorem inSig_of_even_gt {k : ℕ} (hk : 4 ≤ k) (heven : Even k) {X : ℤ} (hX : Even X)
    (hgt : (k : ℤ) ^ 2 - 6 * (k : ℤ) + 4 < 2 * X) : InSig k X := by sorry

end Cycbp
