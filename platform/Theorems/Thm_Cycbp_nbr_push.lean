import Definitions.Def_Cycbp_CyclePend

namespace Cycbp

universe u

theorem nbr_push {V : Type u} {k : ℕ} (hk : 0 < k) (hk4 : 4 ≤ k) {S : SimpleGraph V}
    {c : Fin k → V} (hc : Function.Injective c) (hcyc : CycOf hk c S) {u v : V} (hu : Off c u)
    (hv : Off c v) (huv : S.Adj u v) {j : ℤ} (hvj : S.Adj v (cyc hk c j)) :
    (step k S).Adj u (cyc hk c (j + k - 3)) := by sorry

end Cycbp
