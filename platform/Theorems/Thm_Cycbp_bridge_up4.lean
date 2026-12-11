import Definitions.Def_Cycbp_CyclePend

namespace Cycbp

universe u

theorem bridge_up4 {V : Type u} {k : ℕ} (hk : 0 < k) (hk4 : 4 ≤ k) {G : SimpleGraph V}
    {c : Fin k → V} (hc : Function.Injective c) (hcyc : CycOf hk c G) {u v : V} (hu : Off c u)
    (hv : Off c v) (huv : u ≠ v) {a : ℤ}
    (ha : G.Adj u (cyc hk c a)) (hb : G.Adj v (cyc hk c (a + k - 3))) : (step k G).Adj u v := by sorry

end Cycbp
