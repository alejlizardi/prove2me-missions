import Definitions.Def_RhoMin_Defs
import Definitions.Def_RhoMin_Piece
import Definitions.Def_RhoMin_Dir
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.FinRange
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Count

namespace RhoMin

def PN (u v : ℕ) : Prop := u + 1 = v ∨ v + 1 = u
def VN (f : ℕ → ℕ) (u v : ℕ) : Prop := f u + 1 = f v ∨ f v + 1 = f u
def Arc (f : ℕ → ℕ) (u v : ℕ) : Prop := (PN u v ∧ u % 2 = 0) ∨ (VN f u v ∧ u % 2 = 1)
end RhoMin
