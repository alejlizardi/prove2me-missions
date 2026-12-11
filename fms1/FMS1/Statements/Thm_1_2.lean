import FMS1.Defs.MaxRunningTime
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.Floor.Ring
import FMS1.Support.Thm12Odd5
import FMS1.Support.Thm12K3
import FMS1.Support.Thm12Even

/-!
# Theorem 1.2 (thm:cycles): the maximum running time of the `C_k`-process

Source: Theorem 1.2, main.tex l.161–169 (thm:cycles).
-/

namespace FMS1

open SimpleGraph

/-- **Theorem 1.2** (thm:cycles, main.tex l.161–169). Let `k ≥ 3`. For sufficiently large `n ∈ ℕ`,
the maximum running time `M_{C_k}(n)` of the `C_k`-bootstrap process over all starting graphs on
`n` vertices equals `⌈log_{k-1}(n + k² - 4k + 2)⌉` if `k` is odd, and
`⌈log_{k-1}(2n + k² - 5k)⌉` if `k` is even.

Here `C_k` is `SimpleGraph.cycleGraph k`, "for sufficiently large `n`" means: there is `N`
(depending on `k`) such that the identity holds for all `n ≥ N`. The arithmetic inside the
logarithm is done in `ℝ` (no truncated subtraction), `log_{k-1}` is `Real.logb (k - 1)`, the
ceiling is `Int.ceil`, and the identity is an equation in `ℤ`. -/
theorem maxRunningTime_cycleGraph (k : ℕ) (hk : 3 ≤ k) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (maxRunningTime (cycleGraph k) n : ℤ) =
        if Odd k then
          ⌈Real.logb ((k : ℝ) - 1) ((n : ℝ) + (k : ℝ) ^ 2 - 4 * (k : ℝ) + 2)⌉
        else
          ⌈Real.logb ((k : ℝ) - 1) (2 * (n : ℝ) + (k : ℝ) ^ 2 - 5 * (k : ℝ))⌉ := by
  by_cases hodd : Odd k
  · simp only [if_pos hodd]
    by_cases h3 : k = 3
    · subst h3
      exact maxRunningTime_cycleGraph_three
    · have h5 : 5 ≤ k := by
        obtain ⟨m, rfl⟩ := hodd
        omega
      exact maxRunningTime_cycleGraph_odd5 k hodd h5
  · simp only [if_neg hodd]
    exact maxRunningTime_cycleGraph_even k hk (Nat.not_odd_iff_even.mp hodd)

end FMS1
