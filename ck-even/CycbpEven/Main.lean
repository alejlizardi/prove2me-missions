/-
# The even case of the `C_k` running-time formula

For every even `k ≥ 6` and every `n ≥ k`,

  `M_{C_k}(n) = max(k/2 + 1, ⌈log_{k-1}(2n + k² - 5k)⌉)`.

* `maxRunTime_ge_even` (lower half): the path with an inner chord gives `k/2 + 1`
  (`maxRunTime_ge_half`), the path with a triangle of FMS I gives the logarithm whenever it is at
  least 5 (`exists_rE_le_runTime_even`), and below 5 the logarithm is at most `k/2 + 1`.
* `upper_even_all` (upper half) is in `Hosts.lean`.
* `main_even`, `main_even_logb`, `main_even_fms`: the equality, with `Nat.clog`, with the real
  logarithm, and for the published definition `FMS1.maxRunningTime (cycleGraph k) n`.

Source: Perry unit CT-EVEN, `FINDINGS.md` (R1.4, R1.5, R1.6, R1.7, R2.2, R3).

Status: 0 `sorry`, 0 `axiom`.
-/
import CycbpEven.Hosts
import CycbpEven.Floor
import CycbpEven.Lower
import FMS1.Support.Even.LogForm
import FMS1.Support.MaxBridge

namespace Cycbp

open SimpleGraph

/-- **Lower half**, every even `k ≥ 6`: `max(k/2 + 1, r(n,k)) ≤ M_{C_k}(n)` for `n ≥ k`. -/
theorem maxRunTime_ge_even {k n : ℕ} (hk : 6 ≤ k) (heven : Even k) (hkn : k ≤ n) :
    max (k / 2 + 1) (rE n k) ≤ maxRunTime k n := by
  have hke : k % 2 = 0 := Nat.even_iff.mp heven
  have h1 := maxRunTime_ge_half hk hke hkn
  refine max_le h1 ?_
  by_cases hr : 5 ≤ rE n k
  · obtain ⟨G, hG⟩ := exists_rE_le_runTime_even hk heven hkn hr
    exact hG.trans (runTime_le_maxRunTime k G)
  · omega

/-- **The even formula.** For every even `k ≥ 6` and every `n ≥ k`,
`M_{C_k}(n) = max(k/2 + 1, ⌈log_{k−1}(2n + k² − 5k)⌉)` (the logarithm as `Nat.clog`). -/
theorem main_even (k n : ℕ) (heven : Even k) (hk : 6 ≤ k) (hkn : k ≤ n) :
    maxRunTime k n = max (k / 2 + 1) (rE n k) :=
  le_antisymm (Finset.sup_le fun G _ => upper_even_all hk heven G)
    (maxRunTime_ge_even hk heven hkn)

/-- **The even formula**, real-logarithm form. -/
theorem main_even_logb (k n : ℕ) (heven : Even k) (hk : 6 ≤ k) (hkn : k ≤ n) :
    maxRunTime k n =
      max (k / 2 + 1) ⌈Real.logb ((k : ℝ) - 1) (2 * (n : ℝ) + (k : ℝ) ^ 2 - 5 * (k : ℝ))⌉₊ := by
  rw [main_even k n heven hk hkn]
  congr 1
  have hR : ((2 * n + k ^ 2 - 5 * k : ℕ) : ℝ) = 2 * (n : ℝ) + (k : ℝ) ^ 2 - 5 * (k : ℝ) := by
    have hZ := rE_arg_cast (n := n) (k := k) (by omega) (by omega)
    have := congrArg (fun z : ℤ => (z : ℝ)) hZ
    push_cast at this
    exact_mod_cast this
  have hB : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  rw [← hR, ← hB, Real.natCeil_logb_natCast]
  rfl

/-- **The even formula** for the published definition of the maximum running time. -/
theorem main_even_fms (k n : ℕ) (heven : Even k) (hk : 6 ≤ k) (hkn : k ≤ n) :
    FMS1.maxRunningTime (cycleGraph k) n =
      max (k / 2 + 1) ⌈Real.logb ((k : ℝ) - 1) (2 * (n : ℝ) + (k : ℝ) ^ 2 - 5 * (k : ℝ))⌉₊ := by
  rw [FMS1.maxRunningTime_cycleGraph_eq_maxRunTime k (by omega) n]
  exact main_even_logb k n heven hk hkn

end Cycbp
