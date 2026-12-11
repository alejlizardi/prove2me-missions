import Definitions.Def_Cycbp_ChordA

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

variable {k : ℕ}

/-- `x ∈ W_i`. -/
def Wm (j i : ℕ) (x : ℤ) : Prop := (-(i : ℤ) ≤ x ∧ x ≤ i) ∨ ((j : ℤ) - i ≤ x ∧ x ≤ j + i)

/-- `c_x c_y` is bichromatic (both coloured, i.e. `2x ≠ j ≠ 2y`, with different colours). -/
def BicP (j : ℕ) (x y : ℤ) : Prop :=
  (((2 * x < j ∧ 2 * y < j) ∨ ((j : ℤ) < 2 * x ∧ (j : ℤ) < 2 * y)) ∧ (x + y) % 2 = 1) ∨
  (((2 * x < j ∧ (j : ℤ) < 2 * y) ∨ ((j : ℤ) < 2 * x ∧ 2 * y < j)) ∧ (x + y + j) % 2 = 0)

/-- The gap pairs of level `l`: `c_l c_{j-l}` and `c_{-l} c_{j+l}`. -/
def Gap (j : ℕ) (l x y : ℤ) : Prop :=
  (x = l ∧ y = j - l) ∨ (y = l ∧ x = j - l) ∨ (x = -l ∧ y = j + l) ∨ (y = -l ∧ x = j + l)

/-- `Bip(i)`: the bichromatic pairs of `W_i`, except the gap pairs of levels `i` and `i - 1`. -/
def Bip (j i : ℕ) (x y : ℤ) : Prop :=
  Wm j i x ∧ Wm j i y ∧ BicP j x y ∧ ¬ Gap j i x y ∧ ¬ Gap j ((i : ℤ) - 1) x y

def HoldsBip (k j i : ℕ) (hk : 0 < k) : Prop :=
  ∀ x y, Bip j i x y → (JJ k j i).Adj (cv hk x) (cv hk y)

/-! ## Step P: certificates (hypothesis `Bip(i)`, `1 ≤ i`, `|X_i| ≥ 1`) -/

section StepP

variable (hk5 : 5 ≤ k) {j i : ℕ} (hi : 1 ≤ i) (hX : 2 * i + 2 ≤ j) (hjh : 2 * j + 1 ≤ k)
  (H : HoldsBip k j i (by omega))

include hk5 hi hX hjh H

/-- `y = z_q` with `q` even. -/
def ZE (j i : ℕ) (y : ℤ) : Prop :=
  (-(i : ℤ) ≤ y ∧ y ≤ i ∧ (y + i) % 2 = 0) ∨ ((j : ℤ) - i ≤ y ∧ y ≤ j + i ∧ (y + i + j + 1) % 2 = 0)

end StepP

/-! ## Hub (`j` even, `g = j/2`) -/

/-- `Hub`: every pair `c_g v` with `v ∈ I_g`, and every bichromatic pair of `I_g` except
`c_{g-1} c_{g+1}`, `c_{-g+1} c_{j+g-1}`, `c_{-g} c_{j+g}`. -/
def HubP (j g : ℕ) (x y : ℤ) : Prop :=
  (x = g ∧ y ≠ g ∧ -(g : ℤ) ≤ y ∧ y ≤ j + g) ∨ (y = g ∧ x ≠ g ∧ -(g : ℤ) ≤ x ∧ x ≤ j + g) ∨
  (-(g : ℤ) ≤ x ∧ x ≤ j + g ∧ -(g : ℤ) ≤ y ∧ y ≤ j + g ∧ BicP j x y ∧
    ¬ (x = (g : ℤ) - 1 ∧ y = (g : ℤ) + 1) ∧ ¬ (y = (g : ℤ) - 1 ∧ x = (g : ℤ) + 1) ∧
    ¬ (x = -(g : ℤ) + 1 ∧ y = (j : ℤ) + g - 1) ∧ ¬ (y = -(g : ℤ) + 1 ∧ x = (j : ℤ) + g - 1) ∧
    ¬ (x = -(g : ℤ) ∧ y = (j : ℤ) + g) ∧ ¬ (y = -(g : ℤ) ∧ x = (j : ℤ) + g))

def HoldsHub (k j g : ℕ) (hk : 0 < k) : Prop :=
  ∀ x y, HubP j g x y → (JJ k j g).Adj (cv hk x) (cv hk y)

/-! ## Odd `j ≥ 5`: from Bip to Arc -/

end Cycbp
