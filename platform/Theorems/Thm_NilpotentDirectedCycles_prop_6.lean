import Definitions.Def_NilpotentDirectedCycles_HamCycle
import Definitions.Def_NilpotentDirectedCycles_Layered
import Definitions.Def_NilpotentDirectedCycles_Rich
import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Module.ZMod
import Mathlib.GroupTheory.Frattini
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Sylow

namespace NilpotentDirectedCycles

universe u

theorem prop_6 {primes : Finset ℕ} (hprimes : ∀ p ∈ primes, p.Prime)
    (ht : ∀ p ∈ primes, primes.card < p)
    {K : Type u} [Group K] [Finite K] [Group.IsNilpotent K]
    (hK : (Nat.card K).primeFactors ⊆ primes)
    {m : ℕ} [NeZero m] {A : ZMod m → Set K} (hA : IsRich primes A) :
    HasHamCycle (layeredDigraph A) := by sorry

end NilpotentDirectedCycles
