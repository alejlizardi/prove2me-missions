/-
# The headline theorem with the real logarithm

`main` states the formula with `r n k = Nat.clog (k-1) (n + F k)`; here it is restated literally as
`M_{C_k}(n) = max((k+1)/2, ⌈log_{k−1}(n + k² − 4k + 2)⌉)` with the real logarithm.

Status: 0 `sorry`, 0 `axiom`.
-/
import FMS1.Cycbp.Main
import FMS1.Cycbp.LogForm

namespace Cycbp

/-- **The headline theorem**, real-logarithm form: for every odd `k ≥ 5` and every `n ≥ k`,
`M_{C_k}(n) = max((k+1)/2, ⌈log_{k−1}(n + k² − 4k + 2)⌉)`. -/
theorem main_logb (k n : ℕ) (hodd : Odd k) (hk : 5 ≤ k) (hkn : k ≤ n) :
    maxRunTime k n =
      max ((k + 1) / 2) ⌈Real.logb ((k : ℝ) - 1) ((n : ℝ) + (k : ℝ) ^ 2 - 4 * k + 2)⌉₊ := by
  rw [main k n hodd hk hkn, r_eq_ceil_logb]
  have h1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by push_cast [show 1 ≤ k by omega]; ring
  have h2 : ((F k : ℕ) : ℝ) = (k : ℝ) ^ 2 - 4 * k + 2 := by
    have := F_cast (show 4 ≤ k by omega)
    exact_mod_cast this
  rw [h1, Nat.cast_add, h2,
    show (n : ℝ) + ((k : ℝ) ^ 2 - 4 * k + 2) = (n : ℝ) + (k : ℝ) ^ 2 - 4 * k + 2 by ring]

end Cycbp
