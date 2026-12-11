import Definitions.Def_Cycbp_PathRound
import Mathlib.Tactic.LinearCombination

namespace Cycbp

open SimpleGraph

theorem path_up {k n : ℕ} (hk5 : 5 ≤ k) {x y : Fin n} {s p q : ℕ} (hs : 1 ≤ s)
    (hpq : p + q + s = k - 1) (he : y.val + q = x.val + s * (k - 1) + p)
    (hroom : x.val + p + (k - 1) < n) : HasKPath (PP k n 1) k x y := by sorry

end Cycbp
