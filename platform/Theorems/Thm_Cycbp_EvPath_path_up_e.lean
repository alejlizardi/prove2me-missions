import Definitions.Def_Cycbp_PathRound

namespace Cycbp

open SimpleGraph

namespace EvPath

theorem path_up_e {k n : ℕ} (hk : 4 ≤ k) {x y : Fin n} {s p q : ℕ} (hs : 1 ≤ s)
    (hpq : p + q + s = k - 1) (he : y.val + q = x.val + s * (k - 1) + p)
    (hroom : x.val + p + (k - 1) < n) : HasKPath (PP k n 1) k x y := by sorry

end EvPath

end Cycbp
