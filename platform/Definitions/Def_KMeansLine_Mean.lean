import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic

namespace KMeansLine

/-- `m(a,c)`: the mean of the points `x_{a+1}, ..., x_c` (1-based), for `a < c ≤ n`.
The source's point `x_r` is `x p` with `p.val + 1 = r`, so `a + 1 ≤ r ≤ c` reads
`a ≤ p.val ∧ p.val < c`. The value has no meaning unless `a < c ≤ n`. -/
noncomputable def mean {n : ℕ} (x : Fin n → ℝ) (a c : ℕ) : ℝ :=
  (∑ p : Fin n with a ≤ p.val ∧ p.val < c, x p) / ((c : ℝ) - (a : ℝ))

end KMeansLine
