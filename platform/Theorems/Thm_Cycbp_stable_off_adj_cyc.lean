import Definitions.Def_Cycbp_CyclePend

namespace Cycbp

universe u

theorem stable_off_adj_cyc {V : Type u} {k : ℕ} (hk : 0 < k) (hk4 : 4 ≤ k)
    {S : SimpleGraph V} (hst : step k S = S) (hconn : S.Connected) {c : Fin k → V}
    (hc : Function.Injective c) (hcyc : CycOf hk c S) {u : V} (hu : Off c u) :
    ∃ j : ℤ, S.Adj u (cyc hk c j) := by sorry

end Cycbp
