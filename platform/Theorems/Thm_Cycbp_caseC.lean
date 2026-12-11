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

theorem caseC (hk7 : 7 ≤ k) (hko : k % 2 = 1) {x y : V} (hx : Off c x) (hy : Off c y) (hxy : x ≠ y)
    {ℓ ℓ' : ℕ} {s s' : ℤ} (hlx : Land hk (c := c) (H := H) x ℓ s)
    (hly : Land hk (c := c) (H := H) y ℓ' s') : (proc k H ((k - 1) / 2)).Adj x y := by sorry

end Walk

end Cycbp
