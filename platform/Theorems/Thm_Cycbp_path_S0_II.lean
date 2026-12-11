import Definitions.Def_Cycbp_PathRound
import Mathlib.Tactic.LinearCombination

namespace Cycbp

open SimpleGraph

theorem path_S0_II {k n : ℕ} (hk5 : 5 ≤ k) {x y : Fin n} {p q : ℕ} (hq : 1 ≤ q)
    (hpq : p + q = k - 1) (he : y.val + q = x.val + p) (hpq2 : q + 1 < p)
    (hl : x.val + 1 < q) (hr : (k - 1) + p ≤ n) : HasKPath (PP k n 1) k x y := by sorry

end Cycbp
