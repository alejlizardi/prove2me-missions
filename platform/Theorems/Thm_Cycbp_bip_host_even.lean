import Definitions.Def_Cycbp_PathFn
import Definitions.Def_FMS1_Even_RE
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem bip_host_even [Fintype V] {k : ℕ} (hk : 6 ≤ k) (heven : Even k) {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : k + 1 ≤ Fintype.card V) {R : ℕ → V} {a b : V}
    (hR : IsPathFn G k R a b) (c : G.Coloring Bool) {I : ℕ}
    (hI : max (k / 2) (rE (Fintype.card V) k) ≤ I) {x y : V} (hxy : c x ≠ c y) :
    (proc k G I).Adj x y := by sorry

end Cycbp
