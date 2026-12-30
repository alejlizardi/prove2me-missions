import Definitions.Def_NilpotentDirectedCycles_Cayley
import Definitions.Def_NilpotentDirectedCycles_HamCycle
import Theorems.Thm_NilpotentDirectedCycles_cor_7
import Theorems.Thm_NilpotentDirectedCycles_lem_coset
import Theorems.Thm_NilpotentDirectedCycles_thm_5
import Mathlib.Algebra.Group.TypeTags.Hom
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Rank
import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Set.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.TFAE
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Logic.Relation
import Mathlib.Algebra.Module.ZMod
import Mathlib.GroupTheory.Frattini
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic.Group
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.PGroup
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.Order.Minimal
import Mathlib.GroupTheory.SpecificGroups.ZGroup
import Mathlib.Order.Preorder.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

section

open NilpotentDirectedCycles

theorem solution {G : Type*} [Group G] [Finite G] [Nontrivial G] [Group.IsNilpotent G]
    (hprimes : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → (Nat.card G).primeFactors.card < p)
    (T : Set G) (hT : Subgroup.closure T = ⊤) :
    ((∃ p : ℕ, p.Prime ∧ ∃ f : G →* Multiplicative (ZMod p),
        ∀ s ∈ T, f s = Multiplicative.ofAdd 1) → HasHamCycle (cayleyDigraph T)) ∧
      (T.ncard = Group.rank G → HasHamCycle (cayleyDigraph T)) := by
  exact ⟨fun h => thm_5 hprimes T hT (((lem_coset hprimes T hT).out 2 0).mp h),
    cor_7 hprimes T hT⟩

end
