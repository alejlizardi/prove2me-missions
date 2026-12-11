import FMS1.Support.Even.RE
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Support `ev.log_form`: `rE n k` is the integer ceiling of the real logarithm

For `4 ≤ k` and `3 ≤ n`: `(rE n k : ℤ) = ⌈Real.logb (k − 1) (2n + k² − 5k)⌉`, in the exact shape
of the right-hand side of `FMS1.maxRunningTime_cycleGraph_even`.
-/

namespace Cycbp

theorem rE_eq_ceil_logb (k n : ℕ) (hk : 4 ≤ k) (hn : 3 ≤ n) :
    ((rE n k : ℕ) : ℤ) =
      ⌈Real.logb ((k : ℝ) - 1) (2 * (n : ℝ) + (k : ℝ) ^ 2 - 5 * (k : ℝ))⌉ := by
  have hZ := rE_arg_cast (n := n) (k := k) hk (by omega)
  have hR : ((2 * n + k ^ 2 - 5 * k : ℕ) : ℝ) = 2 * (n : ℝ) + (k : ℝ) ^ 2 - 5 * (k : ℝ) := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hZ
    push_cast at this
    exact_mod_cast this
  have hB : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  have hm : 1 ≤ 2 * n + k ^ 2 - 5 * k := by
    have : 5 * k + 1 ≤ 2 * n + k ^ 2 := by nlinarith
    omega
  have hb : (1 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
    rw [hB]
    have : (4 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hnonneg : 0 ≤ Real.logb ((k - 1 : ℕ) : ℝ) ((2 * n + k ^ 2 - 5 * k : ℕ) : ℝ) :=
    Real.logb_nonneg hb (by exact_mod_cast hm)
  rw [← hR, ← hB, ← Int.natCast_ceil_eq_ceil hnonneg, Real.natCeil_logb_natCast]
  rfl

end Cycbp
