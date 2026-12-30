import Definitions.Def_NilpotentDirectedCycles_HamCycle
import Definitions.Def_NilpotentDirectedCycles_Layered
import Definitions.Def_NilpotentDirectedCycles_Lift
import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.GroupTheory.QuotientGroup.Defs

namespace NilpotentDirectedCycles

theorem lem_1 {K : Type*} [Group K] [Finite K] {m : ℕ} [NeZero m] (A C : ZMod m → Set K)
    (hA : ∀ i, (A i).Nonempty) (H : Subgroup K) [H.Normal] (d : LiftData A C H) :
    (∀ n, {x : K | ∃ c ∈ C (d.idx n), (c : K ⧸ H) = (d.lab n : K ⧸ H) ∧
        x = d.rep n * c * (d.rep (n + 1))⁻¹} ⊆ (H : Set K)) ∧
      (HasHamCycle (layeredDigraph d.liftLabels) → HasHamCycle (layeredDigraph A)) := by sorry

end NilpotentDirectedCycles
