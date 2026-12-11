import Definitions.Def_RhoMin_Defs
import Definitions.Def_RhoMin_Split
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.FinRange
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Data.Set.Card
open RhoMin
open SimpleGraph
variable {n : ℕ} (σ : Equiv.Perm (Fin n)) {t : Fin n}

theorem RhoMin.claimB (ht0 : t.val ≠ 0) : ∃ M : (Gt σ t).Subgraph, M.IsPerfectMatching := by sorry
