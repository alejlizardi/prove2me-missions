import Definitions.Def_RhoMin_Gadget
import Definitions.Def_RhoMin_Orient
import Definitions.Def_RhoMin_Defs
import Definitions.Def_RhoMin_Piece
import Definitions.Def_RhoMin_Dir
import Mathlib.Data.Nat.Log
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.FinRange
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Count
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Inv

namespace RhoMin

/-- Ch(ga, gb; ·) values: gadget Y(ga) (size a + 3), gadget Y(gb) (size b + 3), then the identity. -/
def chain2V (a : ℕ) (ga : ℕ → ℕ) (b : ℕ) (gb : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i < a + 3 then gadV a ga i
  else if i < a + 3 + (b + 3) then (a + 3) + gadV b gb (i - (a + 3)) else i

/-- split an even m ≥ 2 into two odd numbers. -/
def spA (m : ℕ) : ℕ := if (m / 2) % 2 = 1 then m / 2 else m / 2 - 1
def spB (m : ℕ) : ℕ := if (m / 2) % 2 = 1 then m / 2 else m / 2 + 1

def T (r : ℕ) : ℕ → ℕ :=
  if h : r < 9 then id
  else chain2V (spA (r - 7)) (T (spA (r - 7))) (spB (r - 7)) (T (spB (r - 7)))
termination_by r
decreasing_by all_goals (simp only [spA, spB]; split_ifs <;> omega)

def cp2 (q a : ℕ) (ga : ℕ → ℕ) (b : ℕ) (gb : ℕ → ℕ) (eps : Bool) : Pieces :=
  ⟨q, 2, fun j => if j = 0 then a else b, fun j => if j = 0 then ga else gb, eps⟩

/-- The three bounds on a block S with corners c, w. -/
abbrev Bnd (f : ℕ → ℕ) (S : Finset ℕ) (c w R L M : ℕ) : Prop :=
  BoundR (Arc f) S R ∧ BoundL (Arc f) S c w L ∧ BoundM (Arc f) S c w M
end RhoMin
