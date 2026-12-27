import Definitions.Def_KMeansLine_Mean
import Definitions.Def_KMeansLine_State

namespace KMeansLine

variable {n k : ℕ}

/-- The cluster mean `M_j = m(b_{j-1}, b_j)`, for `1 ≤ j ≤ k` (1-based). -/
noncomputable def State.centre (b : State n k) (x : Fin n → ℝ) (j : ℕ) : ℝ :=
  mean x (b.cutAt (j - 1)) (b.cutAt j)

/-- `M_j` is a nearest cluster mean of the state `b` to the real number `y`.
This reading assumes a valid candidate `1 ≤ j ≤ k` and that the clusters of `b` are non-empty;
neither is part of this definition, and `IsStep` supplies both. -/
def IsNearest (x : Fin n → ℝ) (b : State n k) (y : ℝ) (j : ℕ) : Prop :=
  ∀ l, 1 ≤ l → l ≤ k → |y - b.centre x j| ≤ |y - b.centre x l|

/-- `M_j` is the leftmost among the cluster means of `b` nearest to `y`
(nearest mean, ties to the left mean). This reading assumes a valid candidate `1 ≤ j ≤ k` and that
the clusters of `b` are non-empty; neither is part of this definition, and `IsStep` supplies both.
The definition takes the smallest index among the nearest means, which means leftmost when the
points `x` are increasing. -/
def IsLeftmostNearest (x : Fin n → ℝ) (b : State n k) (y : ℝ) (j : ℕ) : Prop :=
  IsNearest x b y j ∧ ∀ l, 1 ≤ l → l ≤ k → IsNearest x b y l → j ≤ l

/-- `b'` is the step of Lloyd's method from `b`: all clusters of `b` are non-empty, and cluster
`j` of `b'` consists of exactly the points assigned to the mean `M_j` of `b`, each point being
assigned to the nearest mean, ties to the left mean. Clusters of `b'` may be empty. -/
structure IsStep (x : Fin n → ℝ) (b b' : State n k) : Prop where
  /-- The state before the step has no empty cluster. -/
  nonempty : b.AllNonempty
  /-- Every point goes to the nearest mean, ties to the left. -/
  assign : ∀ (p : Fin n) (j : ℕ), 1 ≤ j → j ≤ k →
    (p ∈ b'.cluster j ↔ IsLeftmostNearest x b (x p) j)

end KMeansLine
