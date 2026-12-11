import Definitions.Def_Cycbp_CyclePend

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

universe u

variable {V : Type u} {k : ℕ}

section Cyc

variable (hk : 0 < k) {c : Fin k → V} (hc : Function.Injective c)

variable {G : SimpleGraph V} (hcyc : CycOf hk c G)
include hc hcyc

theorem mv_two_down (hk3 : 3 ≤ k) {u : V} (hu : Off c u) {j : ℤ} (h : G.Adj u (cyc hk c j)) :
    (step k G).Adj u (cyc hk c (j - 2)) := by sorry

end Cyc

end Cycbp
