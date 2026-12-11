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

theorem caseB (hk5 : 5 ≤ k) (hko : k % 2 = 1) {x : V} (hx : Off c x) {ℓ : ℕ} {s : ℤ}
    (hl : Land hk (c := c) (H := H) x ℓ s) (a' : ℤ) :
    (proc k H ((k - 1) / 2)).Adj x (cyc hk c a') := by sorry

end Walk

end Cycbp
