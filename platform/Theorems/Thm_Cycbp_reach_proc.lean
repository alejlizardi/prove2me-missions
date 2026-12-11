import Definitions.Def_Cycbp_Basic

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false

universe u

variable {V : Type u} {k : ℕ}

theorem reach_proc (G : SimpleGraph V) : ∀ i a b, (proc k G i).Adj a b → G.Reachable a b := by sorry

end Cycbp
