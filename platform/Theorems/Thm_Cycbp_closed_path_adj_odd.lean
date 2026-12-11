import Definitions.Def_Cycbp_PathFn

namespace Cycbp

universe u

theorem closed_path_adj_odd {V : Type u} {G : SimpleGraph V} {k m : ℕ} (hk : 4 ≤ k)
    (heven : Even k) (hcl : ∀ x y, x ≠ y → HasKPath G k x y → G.Adj x y) {f : ℕ → V} {x y : V}
    (hf : IsPathFn G (m + 1) f x y) (hodd : Odd m) (hm : k ^ 2 ≤ m) : G.Adj x y := by sorry

end Cycbp
