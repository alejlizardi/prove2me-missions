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

theorem mv_land_minus {u : V} {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ + 2 ≤ k) {s : ℤ} {a : ℕ → V}
    (ha : IsPathFn G (ℓ + 1) a u (cyc hk c s)) (hoff : ∀ t, t < ℓ → Off c (a t)) :
    (step k G).Adj u (cyc hk c (s - ℓ - 1)) := by sorry

end Cyc

end Cycbp
