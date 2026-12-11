import Definitions.Def_Cycbp_PathFn

namespace Cycbp

universe u

theorem closed_path_adj_mod {V : Type u} {G : SimpleGraph V} {k m : ℕ} (hk : 4 ≤ k)
    (hcl : ∀ x y, x ≠ y → HasKPath G k x y → G.Adj x y) {f : ℕ → V} {x y : V}
    (hf : IsPathFn G (m + 1) f x y) (hm : m % (k - 2) = 1) : G.Adj x y := by sorry

end Cycbp
