import Definitions.Def_DijkstraThree_Legit

namespace DijkstraThree

/-- `x 0, x 1, ..., x k` is a run of `k` steps: for every `t < k`, the configuration `x t` is not
legitimate and `x (t+1)` is obtained from it by one step. The start `x 0` is arbitrary. The last
configuration `x k` may be legitimate or not, so the step that reaches the first legitimate
configuration is counted. `k = 0` is allowed. The values `x t` for `t > k` are not part of the run
and are unconstrained. -/
def IsRun {n : ℕ} (k : ℕ) (x : ℕ → Config n) : Prop :=
  ∀ t, t < k → ¬ Legit (x t) ∧ Step (x t) (x (t + 1))

end DijkstraThree
