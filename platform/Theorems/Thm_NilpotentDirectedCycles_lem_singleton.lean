import Definitions.Def_NilpotentDirectedCycles_HamCycle
import Definitions.Def_NilpotentDirectedCycles_Layered
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.SetTheory.Cardinal.Finite

namespace NilpotentDirectedCycles

theorem lem_singleton {K : Type*} [Group K] [Finite K] {m : ℕ} [NeZero m] (A : ZMod m → Set K)
    (a : ZMod m → K) (hA : ∀ i, A i = {a i}) :
    HasHamCycle (layeredDigraph A) ↔
      Subgroup.closure {((List.range m).map fun i => a (i : ZMod m)).prod} = ⊤ := by sorry

end NilpotentDirectedCycles
