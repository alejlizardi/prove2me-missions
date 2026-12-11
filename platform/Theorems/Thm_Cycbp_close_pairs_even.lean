import Definitions.Def_Cycbp_PathFn
import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem close_pairs_even [Fintype V] {k : ℕ} (hk : 6 ≤ k) (heven : Even k) {T : SimpleGraph V}
    (hT : T.IsTree) (hcard : k + 1 ≤ Fintype.card V) {R : ℕ → V} {a b : V}
    (hR : IsPathFn T k R a b) {x y : V} (p : T.Walk x y) (hp : p.IsPath) (hodd : Odd p.length)
    (hlen : p.length < k - 1) :
    (proc k T (max (k / 4 + 2) ((k / 4 + 1) / 2 + 3))).Adj x y := by sorry

end Cycbp
