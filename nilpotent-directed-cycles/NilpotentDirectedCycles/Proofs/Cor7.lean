import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Rank
import NilpotentDirectedCycles.Defs.Cayley
import NilpotentDirectedCycles.Defs.HamCycle
import NilpotentDirectedCycles.Proofs.LemCoset
import NilpotentDirectedCycles.Proofs.Thm5
import NilpotentDirectedCycles.Support.RankHom

namespace NilpotentDirectedCycles

/-- Corollary 7 (digraphs). Let `G ≠ 1` be a finite nilpotent group, `t` the number of primes dividing
`|G|`, all of them greater than `t`, and let `T` be a generating set of `G` with exactly `d(G)`
elements, where `d(G)` is the minimum number of generators (Mathlib's `Group.rank`). Then the Cayley
digraph `(G; T)` has a directed Hamiltonian cycle.

The source does not write `G ≠ 1` here. The hypothesis is added because the statement is false for
`G = 1`: then `d(G) = 0`, `T` is empty, and the digraph is one vertex without a loop, which has no
cycle. -/
theorem cor_7 {G : Type*} [Group G] [Finite G] [Nontrivial G] [Group.IsNilpotent G]
    (hprimes : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → (Nat.card G).primeFactors.card < p)
    (T : Set G) (hT : Subgroup.closure T = ⊤) (hcard : T.ncard = Group.rank G) :
    HasHamCycle (cayleyDigraph T) := by
  exact thm_5 hprimes T hT (((lem_coset hprimes T hT).out 2 0).mp
    (exists_hom_of_ncard_eq_rank T hT hcard))

end NilpotentDirectedCycles
