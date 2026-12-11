/-
# `k = 4`: the maximum running time of the `C_4`-bootstrap process for every `n`

Source: CT-EVEN, `FINDINGS.md`, R1.12 Addendum (k = 4), Theorem K4.2(c):

  `M_{C_4}(4) = 1` and `M_{C_4}(n) = ⌈log₃(2n - 4)⌉` for every `n ≥ 5`.

* `main_four`: with `rE n 4 = Nat.clog 3 (2n + 4² - 5·4)` (the even formula at `k = 4`);
* `main_four_clog`: with `Nat.clog 3 (2n - 4)`;
* `main_four_logb`: with the real logarithm;
* `maxRunTime_four_four`: `M_{C_4}(4) = 1`.

Assembly of `upper_four`, `lower_four`, `runTime_le_one_of_card_four`.

Status: 0 `sorry`, 0 `axiom`.
-/
import CycbpEven.Four.Lower
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace Cycbp

open SimpleGraph

/-- **`M_{C_4}(n)` for `n ≥ 5`**, in the form of the even formula: `M_{C_4}(n) = rE n 4`. -/
theorem main_four (n : ℕ) (hn : 5 ≤ n) : maxRunTime 4 n = rE n 4 := by
  refine le_antisymm (Finset.sup_le fun G _ => upper_four n G) ?_
  obtain ⟨G, hG⟩ := lower_four n hn
  exact hG.trans (runTime_le_maxRunTime 4 G)

/-- **`M_{C_4}(n)` for `n ≥ 5`**: `M_{C_4}(n) = ⌈log₃(2n - 4)⌉` (as `Nat.clog`). -/
theorem main_four_clog (n : ℕ) (hn : 5 ≤ n) : maxRunTime 4 n = Nat.clog 3 (2 * n - 4) := by
  rw [main_four n hn, rE_four]

/-- **`M_{C_4}(n)` for `n ≥ 5`**, real-logarithm form: `M_{C_4}(n) = ⌈log₃(2n - 4)⌉`. -/
theorem main_four_logb (n : ℕ) (hn : 5 ≤ n) :
    maxRunTime 4 n = ⌈Real.logb 3 (2 * (n : ℝ) - 4)⌉₊ := by
  rw [main_four_clog n hn]
  have hR : ((2 * n - 4 : ℕ) : ℝ) = 2 * (n : ℝ) - 4 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hB : ((3 : ℕ) : ℝ) = 3 := by norm_num
  rw [← hR, ← hB, Real.natCeil_logb_natCast]

/-- **`M_{C_4}(4) = 1`.** -/
theorem maxRunTime_four_four : maxRunTime 4 4 = 1 := by
  refine le_antisymm (Finset.sup_le fun G _ => runTime_le_one_of_card_four G (by simp)) ?_
  have hadj : ∀ a b : Fin 4, a.val + 1 = b.val → (pathGraph 4).Adj a b := fun a b h => by
    rw [pathGraph_adj]; exact Or.inl h
  have h1 : (proc 4 (pathGraph 4) (0 + 1)).Adj 0 3 :=
    adj_succ_of_four (hadj 0 1 rfl) (hadj 1 2 rfl) (hadj 2 3 rfl) (by decide) (by decide)
      (by decide)
  have h0 : ¬ (proc 4 (pathGraph 4) 0).Adj 0 3 := by
    rw [proc_zero, pathGraph_adj]
    decide
  have := lt_runTime_of_adj h0 h1
  exact le_trans this (runTime_le_maxRunTime 4 _)

end Cycbp
