import Definitions.Def_FMS1_Even_Lower_Inv
import Mathlib.Tactic.LinearCombination

/-!
# Support `evl.step_odd`: the odd-target step of the invariant for `i ≥ 2`

A sequence of `k` indices whose consecutive pairs satisfy `LInv k i` (`i ≥ 2`) and whose ends
have different parity: the ends satisfy `LInv k (i+1)` (inductive step of main.tex Lemma 5.3, in
the symmetric form `±(a − c) ∈ A_{i+1}`).
-/

namespace Cycbp

namespace StepOdd

/-- Weak per-step consequence of `LInv`: an odd step moves by at most `B`, an even step has both
ends `≤ B − 1`. -/
def W (B : ℤ) (x y : ℕ) : Prop :=
  ((x + y) % 2 = 1 → (x : ℤ) - y ≤ B ∧ (y : ℤ) - x ≤ B) ∧
  ((x + y) % 2 = 0 → (x : ℤ) + 1 ≤ B ∧ (y : ℤ) + 1 ≤ B)

end StepOdd

end Cycbp
