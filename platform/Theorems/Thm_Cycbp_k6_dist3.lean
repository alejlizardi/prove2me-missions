import Definitions.Def_Cycbp_PathFn
import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem k6_dist3 [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) (hcard : 7 ≤ Fintype.card V)
    {R : ℕ → V} {a b : V} (hR : IsPathFn T 6 R a b) {g : ℕ → V} {x y : V}
    (hg : IsPathFn T 4 g x y) : (proc 6 T 3).Adj (g 0) (g 3) := by sorry

end Cycbp
