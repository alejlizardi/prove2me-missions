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

theorem walk (hk3 : 3 ≤ k) {u : V} (hu : Off c u) {r : ℕ} {j : ℤ}
    (h : (proc k H r).Adj u (cyc hk c j)) :
    ∀ n : ℕ, ∀ t : ℤ, -(n : ℤ) ≤ t → t ≤ n → (proc k H (r + n)).Adj u (cyc hk c (j + 2 * t)) := by sorry

end Walk

end Cycbp
