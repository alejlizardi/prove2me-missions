import Definitions.Def_RhoMin_Defs
import Definitions.Def_RhoMin_Dir
import Definitions.Def_RhoMin_Piece
import Definitions.Def_RhoMin_Orient
import Definitions.Def_RhoMin_Gadget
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
open RhoMin
variable {f : ℕ → ℕ} {P : Pieces}

theorem RhoMin.arc_cases (hF : Fits f P) {u v : ℕ} (hu : u ∈ P.toData.X) (hv : v ∈ P.toData.X)
    (h : Arc f u v) :
    ∃ j < P.K,
      (P.offs j + 2 ≤ u ∧ u ≤ P.offs j + P.r j + 1 ∧ P.offs j + 2 ≤ v ∧ v ≤ P.offs j + P.r j + 1) ∨
      (u = P.offs j ∧ v = P.offs j + 1) ∨ (u = P.offs j + 2 ∧ v = P.offs j + 1) ∨
      (u = P.offs j + P.r j + 1 ∧ v = P.offs j + P.r j + 2) ∨
      (u = P.offs j + 1 ∧ v = P.offs j + P.r j + 1) ∨ (u = P.offs j + P.r j + 2 ∧ v = P.offs j) ∨
      (u = P.offs j + P.r j + 2 ∧ v = P.offs j + 2) ∨
      (u = P.offs (j + 1) ∧ v = P.offs j + P.r j + 2) ∨ (u = P.offs j + 1 ∧ v = P.offs (j + 1)) := by sorry
