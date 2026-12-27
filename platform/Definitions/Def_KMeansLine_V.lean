import Definitions.Def_KMeansLine_Barrier
import Definitions.Def_KMeansLine_Changes
import Definitions.Def_KMeansLine_Step

namespace KMeansLine

variable {n k i p : ℕ} {x : Fin n → ℝ} {z : ℝ}

/-- The sign `s_j` of the state `b` for the barrier `β`, for `A ≤ j ≤ B`: `true` (the source's `+`)
if `b_j ≥ q_j`, and `false` (the source's `-`) otherwise. -/
def Barrier.sign (β : Barrier x k i p z) (b : State n k) (j : ℕ) : Bool :=
  decide (β.q j ≤ b.cutAt j)

/-- `V(b)`: the number of `j` in `A+1..B` with `s_{j-1} ≠ s_j`. It is defined for every state `b`,
also with empty clusters. -/
def V (β : Barrier x k i p z) (b : State n k) : ℕ :=
  changes β.A β.B (β.sign b)

/-- `d_j = M_j - mu_j`, for `A < j ≤ B`, where `M_j` is the mean of cluster `j` of `b`. It has a
meaning only if that cluster is non-empty. -/
noncomputable def Barrier.d (β : Barrier x k i p z) (b : State n k) (j : ℕ) : ℝ :=
  b.centre x j - β.mu j

end KMeansLine
