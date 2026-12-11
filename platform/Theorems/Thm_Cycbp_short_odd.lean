import Definitions.Def_Cycbp_Far

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

universe u

variable {V : Type u} {k : ℕ}

theorem short_odd (hk7 : 7 ≤ k) (hko : k % 2 = 1) {d : ℕ} (hd0 : k + 2 ≤ d) (hd1 : d + 4 ≤ 2 * k)
    (ho : d % 2 = 1) : (PP k (d + 1) 3).Adj ⟨0, by omega⟩ ⟨d, by omega⟩ := by sorry

end Cycbp
