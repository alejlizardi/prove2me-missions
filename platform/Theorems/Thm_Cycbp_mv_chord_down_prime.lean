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

theorem mv_chord_down_prime (hk3 : 3 ≤ k) {w : V} (hw : Off c w) {p : ℤ} {g : ℕ} (hg1 : 1 ≤ g)
    (hg : g + 2 ≤ k) (h1 : G.Adj w (cyc hk c p)) (h2 : G.Adj w (cyc hk c (p - g))) :
    (step k G).Adj (cyc hk c (p - 1)) (cyc hk c (p - g - 2)) := by sorry

end Cyc

end Cycbp
