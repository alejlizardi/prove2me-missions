import Definitions.Def_Cycbp_CyclePend
import Mathlib.Tactic.LinearCombination

namespace Cycbp

universe u

theorem cross_path {V : Type u} {k : ℕ} (hk : 0 < k) {G : SimpleGraph V} {c : Fin k → V}
    (hc : Function.Injective c) (hcyc : CycOf hk c G) {x : V} (hx : Off c x) {p : ℤ} {g : ℕ}
    (hg1 : 1 ≤ g) (hg : g + 2 ≤ k) (h1 : G.Adj x (cyc hk c (p - g + 1)))
    (h2 : G.Adj x (cyc hk c (p + 1))) : (step k G).Adj (cyc hk c p) (cyc hk c (p - g - 1)) := by sorry

end Cycbp
