import Definitions.Def_Cycbp_PathFn

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

universe u

variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {k : ℕ}

/-- The output of the extraction: a `k`-path `W` inside `M`, `x, y ∈ M`, `|M| ≤ 2k-3`, and every
vertex of `M` is joined to `W` by a walk inside `M`. -/
def Extracted (G : SimpleGraph V) (k : ℕ) (x y : V) (M : Finset V) (W : ℕ → V) : Prop :=
  (∃ w0 w1, IsPathFn G k W w0 w1) ∧ (∀ t, t < k → W t ∈ M) ∧ x ∈ M ∧ y ∈ M ∧ M.card + 3 ≤ 2 * k ∧
  ∀ z ∈ M, ∃ t, t < k ∧ ∃ w : G.Walk z (W t), ∀ v ∈ w.support, v ∈ M

/-- The vertex set of a path function. -/
def pset (n : ℕ) (f : ℕ → V) : Finset V := (Finset.range n).image f

end Cycbp
