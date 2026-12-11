/-
# r(n,k) is literally ⌈log_{k−1}(n + k² − 4k + 2)⌉

Kept in its own file because it is the only place that needs real analysis (heavy to import).

Status: 0 `sorry`, 0 `axiom`.
-/
import FMS1.Cycbp.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace Cycbp

/-- `r n k` equals the ceiling of the real logarithm `log_{k−1}(n + F)` (for every `n`, `k`). -/
theorem r_eq_ceil_logb (n k : ℕ) :
    r n k = ⌈Real.logb ((k - 1 : ℕ) : ℝ) ((n + F k : ℕ) : ℝ)⌉₊ :=
  (Real.natCeil_logb_natCast _ _).symm

end Cycbp
