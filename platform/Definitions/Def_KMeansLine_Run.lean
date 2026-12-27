import Definitions.Def_KMeansLine_Step

namespace KMeansLine

/-- `b 0, b 1, ..., b T` is a run with `T` steps: each `b (t+1)` is the step of `b t` and differs
from it. By `IsStep.nonempty` the states `b 0, ..., b (T-1)` have no empty cluster; `b T` may have
one. `T = 0` is allowed. The values `b t` for `t > T` are not part of the run and are
unconstrained. -/
def IsRun {n k : ℕ} (x : Fin n → ℝ) (T : ℕ) (b : ℕ → State n k) : Prop :=
  ∀ t, t < T → IsStep x (b t) (b (t + 1)) ∧ b (t + 1) ≠ b t

end KMeansLine
