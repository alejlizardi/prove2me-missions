import Definitions.Def_Cycbp_CyclePend

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

universe u

variable {V : Type u} {k : ℕ}

section Walk

variable (hk : 0 < k) {c : Fin k → V} (hc : Function.Injective c) {H : SimpleGraph V}
  (hcyc : CycOf hk c H)
include hc hcyc

omit hc hcyc in

theorem caseC5 (hk : 0 < 5) {c : Fin 5 → V} (hc : Function.Injective c) {H : SimpleGraph V}
    (hcyc : CycOf hk c H) {x y : V} (hx : Off c x) (hy : Off c y) (hxy : x ≠ y) {s s' : ℤ}
    (hxs : H.Adj x (cyc hk c s)) (hys : H.Adj y (cyc hk c s')) : (proc 5 H 2).Adj x y := by sorry

end Walk

end Cycbp
