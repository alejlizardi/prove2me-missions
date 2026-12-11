import Definitions.Def_Cycbp_CyclePend

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

universe u

variable {V : Type u} {k : ℕ}

theorem half (hk5 : 5 ≤ k) (hko : k % 2 = 1) {β : ℤ} (h0 : -2 * (k : ℤ) ≤ β) (h1 : β < 2 * k)
    (hn : NotPM1 k β) : ∃ m : ℤ, 3 - (k : ℤ) ≤ 2 * m ∧ 2 * m ≤ k - 3 ∧
      (β = 2 * m ∨ β = 2 * m + k ∨ β = 2 * m - k ∨ β = 2 * m + 2 * k ∨ β = 2 * m - 2 * k) := by sorry

end Cycbp
