import Definitions.Def_Cycbp_PathRound

namespace Cycbp

open SimpleGraph

namespace EvPath

theorem path_S0_I_e {k n : ℕ} (hk : 4 ≤ k) {x y : Fin n} {p q : ℕ} (hq : 1 ≤ q)
    (hpq : p + q = k - 1) (he : y.val + q = x.val + p) (hpq2 : q + 1 < p)
    (hl : q ≤ x.val + 1) (hr : x.val + (k - 1) + 1 < n) : HasKPath (PP k n 1) k x y := by sorry

end EvPath

end Cycbp
