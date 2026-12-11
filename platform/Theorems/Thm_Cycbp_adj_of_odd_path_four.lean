import Definitions.Def_Cycbp_PathFn

namespace Cycbp

open SimpleGraph

universe u

theorem adj_of_odd_path_four {V : Type u} {G : SimpleGraph V} {u : ℕ → V} {x y : V} {d i : ℕ}
    (hu : IsPathFn G (d + 1) u x y) (hodd : d % 2 = 1) (hd : d ≤ 3 ^ i) :
    (proc 4 G i).Adj x y := by sorry

end Cycbp
