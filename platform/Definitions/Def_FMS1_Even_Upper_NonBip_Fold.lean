import Definitions.Def_Cycbp_PathFn

/-!
# Support definition `evn.fold`: walk functions, minimal odd walks, fold walks

A walk is a function `u : ℕ → V` with `u p ~ u (p+1)` for `p < L` (`WalkFn`).
`FoldWalk G u L c` (the shape of a shortest odd walk, Claim 6.7 of the paper in position form): `u` is a
walk of length `L` and two positions `p < q` carry the same vertex only if they are mirror images about the
fold edge `u c u (c+1)`, i.e. `p + q = 2c + 1`. In the paper's notation `ℓ = c`, `ℓ' = L − 1 − c`,
`v_j = u (c − j)`, `w_j = u (c + 1 + j)`; the mirror condition is "`v_j = w_{j'}` only if `j = j'`", and both
arms `u 0 … u c` and `u (c+1) … u L` are paths.
-/

namespace Cycbp

universe u

variable {V : Type u}

/-- `u 0, u 1, …, u L` is a walk of `G`. -/
def WalkFn (G : SimpleGraph V) (L : ℕ) (u : ℕ → V) : Prop :=
  ∀ p, p < L → G.Adj (u p) (u (p + 1))

/-- `u` is an odd walk of length `L` from `x` to `y`, and no odd walk from `x` to `y` is shorter. -/
structure MinOddWalk (G : SimpleGraph V) (x y : V) (L : ℕ) (u : ℕ → V) : Prop where
  odd : Odd L
  walk : WalkFn G L u
  start : u 0 = x
  stop : u L = y
  min : ∀ (L' : ℕ) (u' : ℕ → V), Odd L' → WalkFn G L' u' → u' 0 = x → u' L' = y → L ≤ L'

/-- A fold walk: a walk of length `L` whose only repeated vertices sit at mirror positions about the
fold edge `u c u (c+1)`. -/
structure FoldWalk (G : SimpleGraph V) (u : ℕ → V) (L c : ℕ) : Prop where
  walk : WalkFn G L u
  sym : ∀ p q, p < q → q ≤ L → u p = u q → p + q = 2 * c + 1

end Cycbp
