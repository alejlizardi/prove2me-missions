import Definitions.Def_Cycbp_PathFn

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem short_oddWalk_even [Fintype V] {k : ℕ} (hk : 6 ≤ k) (heven : Even k) {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : k + 1 ≤ Fintype.card V) {R : ℕ → V} {a b : V}
    (hR : IsPathFn G k R a b) {x y : V} (hxy : x ≠ y) (w : G.Walk x y) (hw : Odd w.length)
    (hlen : w.length < 4 * (k - 1) ^ 2) : (proc k G (k / 2 + 1)).Adj x y := by sorry

end Cycbp
