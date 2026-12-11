import Definitions.Def_Cycbp_CyclePend

namespace Cycbp

universe u

theorem stable_off_cross {V : Type u} {k : ℕ} (hk : 0 < k) (hk4 : 4 ≤ k) (heven : Even k)
    {S : SimpleGraph V} (hst : step k S = S) {c : Fin k → V} (hc : Function.Injective c)
    (hcyc : CycOf hk c S) {x y : V} (hx : Off c x) (hy : Off c y) (hxy : x ≠ y) {a b : ℤ}
    (hya : S.Adj y (cyc hk c a)) (hxb : S.Adj x (cyc hk c b)) (hab : Odd (b - a)) :
    S.Adj x y := by sorry

end Cycbp
