import Definitions.Def_Cycbp_Far

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

universe u

variable {V : Type u} {k : ℕ}

theorem short_even (hk5 : 5 ≤ k) (hko : k % 2 = 1) {d : ℕ} (hd0 : k + 1 ≤ d) (hd1 : d + 4 ≤ 2 * k)
    (he : d % 2 = 0) : (PP k (d + 1) 2).Adj ⟨0, by omega⟩ ⟨d, by omega⟩ := by sorry

end Cycbp
