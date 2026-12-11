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

theorem caseA (hk5 : 5 ≤ k) (hko : k % 2 = 1) {w : V} (hw : Off c w) {s0 : ℤ}
    (hws : H.Adj w (cyc hk c s0)) {a a' : ℤ} (hne : cyc hk c a ≠ cyc hk c a') :
    (proc k H ((k - 1) / 2)).Adj (cyc hk c a) (cyc hk c a') := by sorry

end Walk

end Cycbp
