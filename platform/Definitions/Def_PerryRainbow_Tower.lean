import Definitions.Def_PerryRainbow_Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Set.Card
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.ZMod.Defs
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Pi

namespace PerryRainbow

/-- The colours `(i, s)` of `G_j`: on the lowest level every `s` in `Z_3`, on each higher level only
`s ≠ 0`, that is `s = 1` or `s = -1`. -/
abbrev TowerColour (j : ℕ) : Type :=
  {c : Fin j × ZMod 3 // (c.1 : ℕ) = 0 ∨ c.2 = 1 ∨ c.2 = -1}

/-- The vertices of `G_j`: `Sum.inl x` is `(x, L)` and `Sum.inr x` is `(x, R)`, `x ∈ Z_3^j`. -/
abbrev TowerVertex (j : ℕ) : Type :=
  (Fin j → ZMod 3) ⊕ (Fin j → ZMod 3)

/-- The `y` for which colour `(i, s)` joins `(x, L)` to `(y, R)`:
`y_i = x_i + s`, `y_l = -x_l` for `l < i`, `y_l = x_l` for `l > i`. -/
def towerStep {j : ℕ} (c : TowerColour j) (x : Fin j → ZMod 3) : Fin j → ZMod 3 :=
  fun l => if l < c.1.1 then -x l else if l = c.1.1 then x l + c.1.2 else x l

/-- The graph `G_j`: `(x, L)` and `(y, R)` are adjacent when some colour joins them; there are no
edges inside a side. -/
def tower (j : ℕ) : SimpleGraph (TowerVertex j) where
  Adj
    | .inl x, .inr y => ∃ c : TowerColour j, towerStep c x = y
    | .inr y, .inl x => ∃ c : TowerColour j, towerStep c x = y
    | _, _ => False
  symm := ⟨by rintro (x | x) (y | y) h <;> exact h⟩
  loopless := ⟨by rintro (x | x) h <;> exact h⟩

end PerryRainbow
