import Definitions.Def_Cycbp_PathFn

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u} {G : SimpleGraph V}

variable [DecidableEq V]

theorem landing_of_walk (M W : Finset V) {z u : V} (hu : u ∈ W) (w : G.Walk z u)
    (hw : ∀ v ∈ w.support, v ∈ M) :
    ∃ (ℓ : ℕ) (a : ℕ → V) (u' : V), IsPathFn G (ℓ + 1) a z u' ∧ u' ∈ W ∧
      (∀ t, t < ℓ → a t ∈ M ∧ a t ∉ W) ∧ ℓ ≤ (M \ W).card := by sorry

end Cycbp
