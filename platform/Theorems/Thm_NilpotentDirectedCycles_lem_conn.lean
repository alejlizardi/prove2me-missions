import Definitions.Def_NilpotentDirectedCycles_Layered
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Logic.Relation
import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Data.ZMod.Basic

namespace NilpotentDirectedCycles

open scoped Pointwise

theorem lem_conn {K : Type*} [Group K] [Finite K] {m : ℕ} [NeZero m] (A : ZMod m → Set K)
    (hA : ∀ i, (A i).Nonempty) :
    (∀ x y, Relation.ReflTransGen (layeredDigraph A).Adj x y) ↔
      Subgroup.closure ((List.range m).map fun i => A (i : ZMod m)).prod = ⊤ := by sorry

end NilpotentDirectedCycles
