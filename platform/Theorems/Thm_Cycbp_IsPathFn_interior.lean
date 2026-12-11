import Definitions.Def_Cycbp_PathFn

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u} {G : SimpleGraph V}

theorem IsPathFn.interior {k : ℕ} {f : ℕ → V} {x y : V} (h : IsPathFn G k f x y) {i : ℕ}
    (hi0 : 0 < i) (hik : i + 1 < k) {a b : V} (hN : ∀ w, G.Adj (f i) w → w = a ∨ w = b) :
    (f (i - 1) = a ∧ f (i + 1) = b) ∨ (f (i - 1) = b ∧ f (i + 1) = a) := by sorry

end Cycbp
