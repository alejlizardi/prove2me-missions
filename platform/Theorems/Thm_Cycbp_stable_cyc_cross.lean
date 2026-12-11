import Definitions.Def_Cycbp_CyclePend
import Mathlib.Tactic.LinearCombination

namespace Cycbp

universe u

theorem stable_cyc_cross {V : Type u} {k : ℕ} (hk : 0 < k) (hk4 : 4 ≤ k) (heven : Even k)
    {S : SimpleGraph V} (hst : step k S = S) {c : Fin k → V} (hc : Function.Injective c)
    (hcyc : CycOf hk c S) {x : V} (hx : Off c x) {a : ℤ} (hxa : S.Adj x (cyc hk c a))
    {i j : ℤ} (hij : Odd (i - j)) : S.Adj (cyc hk c i) (cyc hk c j) := by sorry

end Cycbp
