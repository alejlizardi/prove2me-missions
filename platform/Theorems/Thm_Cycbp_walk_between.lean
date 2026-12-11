import Definitions.Def_Cycbp_PathFn

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u} {G : SimpleGraph V}

theorem walk_between {n : ℕ} {f : ℕ → V} {a b : V} (hf : IsPathFn G n f a b) {i j : ℕ}
    (hi : i < n) (hj : j < n) : ∃ w : G.Walk (f i) (f j), ∀ z ∈ w.support, ∃ t, t < n ∧ f t = z := by sorry

variable [DecidableEq V]

end Cycbp
