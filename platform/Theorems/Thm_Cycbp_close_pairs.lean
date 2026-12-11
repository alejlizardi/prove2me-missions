import Definitions.Def_Cycbp_PathFn

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

universe u

variable {V : Type u} {k : ℕ}

open Classical in

theorem close_pairs [Fintype V] (hk5 : 5 ≤ k) (hko : k % 2 = 1) {G : SimpleGraph V} {x y : V}
    (hxy : x ≠ y) (hna : ¬ G.Adj x y) {d : ℕ} {p : ℕ → V} (hP : IsPathFn G (d + 1) p x y)
    (hd : d + 2 ≤ k) {q : ℕ → V} {a b : V} (hQ : IsPathFn G k q a b) (hreach : G.Reachable x a)
    (hbig : k + 1 ≤ (Finset.univ.filter (G.Reachable x)).card) :
    (proc k G ((k + 1) / 2)).Adj x y := by sorry

end Cycbp
