import Definitions.Def_Cycbp_PathFn

namespace Cycbp

universe u

theorem closed_path_adj_mod_aux {V : Type u} {G : SimpleGraph V} {k : ℕ} (hk : 4 ≤ k)
    (hcl : ∀ x y, x ≠ y → HasKPath G k x y → G.Adj x y) :
    ∀ m : ℕ, ∀ (f : ℕ → V) (x y : V), IsPathFn G (m + 1) f x y → m % (k - 2) = 1 →
      G.Adj x y := by sorry

end Cycbp
