import Definitions.Def_Cycbp_Basic

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false

universe u

variable {V : Type u} {k : ℕ}

open Classical in

theorem upper {n : ℕ} (hk5 : 5 ≤ k) (hko : k % 2 = 1) (G : SimpleGraph (Fin n)) :
    runTime k G ≤ max ((k + 1) / 2) (r n k) := by sorry

end Cycbp
