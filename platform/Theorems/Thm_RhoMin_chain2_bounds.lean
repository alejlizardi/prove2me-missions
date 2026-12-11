import Definitions.Def_RhoMin_Defs
import Definitions.Def_RhoMin_Dir
import Definitions.Def_RhoMin_Piece
import Definitions.Def_RhoMin_Orient
import Definitions.Def_RhoMin_Gadget
import Definitions.Def_RhoMin_Every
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
open RhoMin

theorem RhoMin.chain2_bounds {f : ℕ → ℕ} {q a b : ℕ} {ga gb : ℕ → ℕ} {eps : Bool} {R L M n' cK : ℕ}
    (hF : Fits f (cp2 q a ga b gb eps))
    (Ha : Bnd f (Finset.Ico (q + 2) (q + 2 + a)) (q + 2) (q + 2 + a - 1) R L M)
    (Hb : Bnd f (Finset.Ico (q + (a + 3) + 2) (q + (a + 3) + 2 + b)) (q + (a + 3) + 2)
      (q + (a + 3) + 2 + b - 1) R L M)
    (hn' : n' = q + (a + 3) + (b + 3) + (if eps then 1 else 0)) (hcK : cK = q + (a + 3) + (b + 3)) :
    Bnd f (Finset.Ico q n') q cK (max (max R (M + 1)) (2 * 2 + 2 * L + 5)) (2 * 2 + L + 3)
      (2 * 2 + 2 * L + 7) := by sorry
