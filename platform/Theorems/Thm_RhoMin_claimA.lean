import Definitions.Def_RhoMin_Defs
import Definitions.Def_RhoMin_Split
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.FinRange
import Mathlib.Data.Finset.Lattice.Fold
open RhoMin
variable {n : ℕ}
variable (σ : Equiv.Perm (Fin n)) (t : Fin n)

theorem RhoMin.claimA (o : Fin n) (ho : o.val = 0) (hto : t ≠ o) (M : (Gt σ t).Subgraph)
    (hM : M.IsPerfectMatching) :
    ∃ l : List (Fin n), (o :: l).Nodup ∧ Alt σ true (o :: l) ∧
      (o :: l).getLast (List.cons_ne_nil _ _) = t := by sorry
