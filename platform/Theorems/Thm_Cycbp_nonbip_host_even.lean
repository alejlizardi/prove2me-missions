import Definitions.Def_Cycbp_PathFn
import Definitions.Def_FMS1_Even_RE
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem nonbip_host_even [Fintype V] {k : ℕ} (hk : 6 ≤ k) (heven : Even k) {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : k + 1 ≤ Fintype.card V) {R : ℕ → V} {a b : V}
    (hR : IsPathFn G k R a b) (hnb : ¬ G.Colorable 2) {n : ℕ} (hn : Fintype.card V ≤ n) {I : ℕ}
    (hI : max (k / 2 + 1) (rE n k) ≤ I) : proc k G I = ⊤ := by sorry

end Cycbp
