import Definitions.Def_Cycbp_PathFn

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u} {G : SimpleGraph V}

theorem exists_walk_fn (f : ℕ → V) : ∀ (n i : ℕ),
    (∀ t, t < n → G.Adj (f (i + t)) (f (i + t + 1))) →
      ∃ p : G.Walk (f i) (f (i + n)), p.support = (List.range (n + 1)).map (fun t => f (i + t)) := by sorry

end Cycbp
