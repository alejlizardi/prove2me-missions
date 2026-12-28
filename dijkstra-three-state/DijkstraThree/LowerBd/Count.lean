import DijkstraThree.Defs.Exact
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace DijkstraThree

theorem sum_lin (m : ℕ) (f : ℕ → ℤ) (u v : ℤ) (hf : ∀ j : ℕ, f j = u + v * j) :
    2 * ∑ j ∈ Finset.range m, f j = 2 * m * u + v * (m * (m - 1)) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, mul_add, ih, hf]; push_cast; ring

/-- The count: `Pos(end) - Pos(start)` plus the weights of the three phases is `F(n,a)`, where
`n = 3a + c + 2`, `N = 3a + c + 1`, `b = 2a + c` and `N - 2a = 3K + 3`. `P` is `Pos(start)`. -/
theorem low_count (a c K : ℕ) (hK : a + c = 3 * K + 2) (P : ℤ)
    (hP : 2 * P = 2 * (3 * (a : ℤ) + c) - (2 * a * (2 * a + c) + a * (a - 1))
      + (2 * a + c) * (2 * a + c - 1)) :
    (((-2 - P
        + (∑ j ∈ Finset.range a, 3 * (2 * (a : ℤ) + c - j - 1))
        + (∑ j ∈ Finset.range a, (14 - 2 * (3 * (a : ℤ) + c + 1) + 12 * j))
        + (∑ i ∈ Finset.range K, (10 * (3 * (a : ℤ) + c + 1) + 5 - 6 * (3 * i + 6)))
        + (10 * (3 * (a : ℤ) + c + 1) - 15) : ℤ)) : ℚ)
      = F (3 * a + c + 2) (a : ℤ) := by
  have h1 := sum_lin a (fun j => 3 * (2 * (a : ℤ) + c - j - 1)) (3 * (2 * a + c - 1)) (-3)
    (fun j => by ring)
  have h2 := sum_lin a (fun j => 14 - 2 * (3 * (a : ℤ) + c + 1) + 12 * j)
    (14 - 2 * (3 * (a : ℤ) + c + 1)) 12 (fun j => by ring)
  have h3 := sum_lin K (fun i => 10 * (3 * (a : ℤ) + c + 1) + 5 - 6 * (3 * i + 6))
    (10 * (3 * (a : ℤ) + c + 1) - 31) (-18) (fun j => by ring)
  generalize (∑ j ∈ Finset.range a, 3 * (2 * (a : ℤ) + c - j - 1)) = S1 at *
  generalize (∑ j ∈ Finset.range a, (14 - 2 * (3 * (a : ℤ) + c + 1) + 12 * j)) = S2 at *
  generalize (∑ i ∈ Finset.range K, (10 * (3 * (a : ℤ) + c + 1) + 5 - 6 * (3 * i + 6))) = S3 at *
  have hc : (c : ℚ) = 3 * K + 2 - a := by
    have : (a : ℚ) + c = 3 * K + 2 := by exact_mod_cast hK
    linear_combination this
  have q0 := congrArg (Int.cast : ℤ → ℚ) hP
  have q1 := congrArg (Int.cast : ℤ → ℚ) h1
  have q2 := congrArg (Int.cast : ℤ → ℚ) h2
  have q3 := congrArg (Int.cast : ℤ → ℚ) h3
  push_cast at q0 q1 q2 q3
  unfold F
  push_cast
  rw [hc] at *
  linear_combination (q1 + q2 + q3 - q0) / 2

end DijkstraThree
