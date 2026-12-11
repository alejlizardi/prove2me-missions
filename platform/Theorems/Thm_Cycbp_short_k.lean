import Definitions.Def_Cycbp_Far

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

universe u

variable {V : Type u} {k : ℕ}

theorem short_k (hk5 : 5 ≤ k) (hko : k % 2 = 1) :
    (PP k (k + 1) ((k + 1) / 2)).Adj ⟨0, by omega⟩ ⟨k, by omega⟩ := by sorry

end Cycbp
