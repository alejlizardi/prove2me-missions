import Definitions.Def_RhoMin_Defs
import Definitions.Def_RhoMin_Dir
import Definitions.Def_RhoMin_Piece
import Definitions.Def_RhoMin_Orient
import Definitions.Def_RhoMin_Gadget
import Definitions.Def_RhoMin_Every
import Definitions.Def_RhoMin_Split
import Theorems.Thm_RhoMin_claimA
import Theorems.Thm_RhoMin_claimB
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.FinRange
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Data.Set.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open RhoMin
variable {n : ℕ}

theorem solution (σ : Equiv.Perm (Fin n)) (o : Fin n) (ho : o.val = 0) (t : Fin n) (ht : t ≠ o) :
    ∃ l : List (Fin n), (o :: l).Nodup ∧ Alt σ true (o :: l) ∧
      (o :: l).getLast (List.cons_ne_nil _ _) = t := by
  have ht0 : t.val ≠ 0 := fun h => ht (Fin.ext (by rw [h, ho]))
  obtain ⟨M, hM⟩ := claimB σ ht0
  exact claimA σ t o ho ht M hM
