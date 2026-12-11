import Definitions.Def_RhoMin_Defs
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

theorem RhoMin.reach (σ : Equiv.Perm (Fin n)) (o : Fin n) (ho : o.val = 0) (t : Fin n) (ht : t ≠ o) :
    ∃ l : List (Fin n), (o :: l).Nodup ∧ Alt σ true (o :: l) ∧
      (o :: l).getLast (List.cons_ne_nil _ _) = t := by sorry
