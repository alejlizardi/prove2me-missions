import Definitions.Def_Cycbp_PathFn

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem adj_of_odd_path {k : ℕ} (hk : 4 ≤ k) (heven : Even k) {G : SimpleGraph V} {u : ℕ → V}
    {x y : V} {d r : ℕ} (hu : IsPathFn G (d + 1) u x y) (hodd : d % 2 = 1) (hd : k - 1 ≤ d)
    (hr : 2 ≤ r) (hD : d ≤ (k - 1) ^ (r - 2) * (((k - 1) ^ 2 + 4 * (k - 1) - 3) / 2)) :
    (proc k G r).Adj x y := by sorry

end Cycbp
