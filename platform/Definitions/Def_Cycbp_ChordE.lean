import Definitions.Def_Cycbp_ChordBase

namespace Cycbp

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

open SimpleGraph

variable {k : ℕ}

/-! ## Round 1 -/

/-! ## The near-clique invariant Cl(i) (`j` even) -/

/-- `Cl(i)`: every pair of the arc `I_i = [-i, j+i]`, except the four pairs between `{-i, -i+1}`
and `{j+i-1, j+i}`. (As a predicate on representatives.) -/
def Cl (j i : ℕ) (x y : ℤ) : Prop :=
  -(i : ℤ) ≤ x ∧ x ≤ j + i ∧ -(i : ℤ) ≤ y ∧ y ≤ j + i ∧ x ≠ y ∧
  ¬ ((x = -i ∨ x = -i + 1) ∧ (y = j + i - 1 ∨ y = j + i)) ∧
  ¬ ((y = -i ∨ y = -i + 1) ∧ (x = j + i - 1 ∨ x = j + i))

/-- The pairs of `Cl(i)` are edges of `J_i`. -/
def HoldsCl (k j i : ℕ) (hk : 0 < k) : Prop := ∀ x y, Cl j i x y → (JJ k j i).Adj (cv hk x) (cv hk y)

/-! ## Step E: from Cl(i) with |Y_i| ≥ 2 (`N = j + 2i + 1`, `y_t = c_{t-i}`) -/

/-! ## Step F: from Cl(i₁), where the arc is everything, to K_k -/

/-! ## The chain of Cl's, and J(k,2) -/

end Cycbp
