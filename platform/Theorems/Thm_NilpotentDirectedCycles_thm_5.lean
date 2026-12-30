import Definitions.Def_NilpotentDirectedCycles_Cayley
import Definitions.Def_NilpotentDirectedCycles_HamCycle
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Set.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.SetTheory.Cardinal.Finite

namespace NilpotentDirectedCycles

open scoped Pointwise

theorem thm_5 {G : Type*} [Group G] [Finite G] [Nontrivial G] [Group.IsNilpotent G]
    (hprimes : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → (Nat.card G).primeFactors.card < p)
    (T : Set G) (hT : Subgroup.closure T = ⊤)
    (hcoset : ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊤ ∧ ∃ g : G, T ⊆ g • (N : Set G)) :
    HasHamCycle (cayleyDigraph T) := by sorry

end NilpotentDirectedCycles
