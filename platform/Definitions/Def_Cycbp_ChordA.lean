import Definitions.Def_Cycbp_ChordE

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

variable {k : ℕ}

/-- `Arc(i)` (paper: BA(i)), `j` odd, `i ≥ i₀ = (j-1)/2`: the bichromatic pairs of `I_i = [-i, j+i]`,
except `c_{-i} c_{j+i}`, `c_{-i+1} c_{j+i-1}` and, for `i = i₀` only, `c_{i₀-1} c_{j-i₀+1}`. -/
def Arc (j i : ℕ) (x y : ℤ) : Prop :=
  -(i : ℤ) ≤ x ∧ x ≤ j + i ∧ -(i : ℤ) ≤ y ∧ y ≤ j + i ∧ (x + y) % 2 = 1 ∧
  ¬ (x = -i ∧ y = j + i) ∧ ¬ (y = -i ∧ x = j + i) ∧
  ¬ (x = -i + 1 ∧ y = j + i - 1) ∧ ¬ (y = -i + 1 ∧ x = j + i - 1) ∧
  ¬ (2 * i + 1 = j ∧ x = (i : ℤ) - 1 ∧ y = (j : ℤ) - i + 1) ∧
  ¬ (2 * i + 1 = j ∧ y = (i : ℤ) - 1 ∧ x = (j : ℤ) - i + 1)

def HoldsArc (k j i : ℕ) (hk : 0 < k) : Prop :=
  ∀ x y, Arc j i x y → (JJ k j i).Adj (cv hk x) (cv hk y)

/-! ## Step A -/

/-! ## Last and step L -/

/-- `Last` (`j` odd, `j + 2i + 2 = k`, `u = c_{j+i+1}` the only vertex outside `I_i`): every
bichromatic pair of `I_i` except `c_{-i} c_{j+i}`, and every pair `u v`. -/
def LastP (j i : ℕ) (x y : ℤ) : Prop :=
  (-(i : ℤ) ≤ x ∧ x ≤ j + i ∧ -(i : ℤ) ≤ y ∧ y ≤ j + i ∧ (x + y) % 2 = 1 ∧
    ¬ (x = -i ∧ y = j + i) ∧ ¬ (y = -i ∧ x = j + i)) ∨
  (x = j + i + 1 ∧ -(i : ℤ) ≤ y ∧ y ≤ j + i) ∨ (y = j + i + 1 ∧ -(i : ℤ) ≤ x ∧ x ≤ j + i)

/-- `Last` with arc index `i`, as edges of `J_r` (it is used with `r = i + 1`). -/
def HoldsLast (k j i r : ℕ) (hk : 0 < k) : Prop :=
  ∀ x y, LastP j i x y → (JJ k j r).Adj (cv hk x) (cv hk y)

/-! ## The odd chain and J(k,3) -/

end Cycbp
