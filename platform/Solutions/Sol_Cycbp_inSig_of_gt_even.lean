import Definitions.Def_Cycbp_Sylvester
import Theorems.Thm_Cycbp_inSig_of_even_gt
import Mathlib.Tactic.LinearCombination

open Cycbp

theorem solution {k : ℕ} (hk : 4 ≤ k) (heven : Even k) {X : ℤ} (hXe : Even X)
    (hX : (k : ℤ) ^ 2 - 6 * k + 4 < 2 * X) : InSig k X := by
  exact inSig_of_even_gt hk heven hXe hX
