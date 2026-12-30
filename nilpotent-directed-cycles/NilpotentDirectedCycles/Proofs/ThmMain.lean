import Mathlib.Algebra.Group.TypeTags.Hom
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Rank
import NilpotentDirectedCycles.Defs.Cayley
import NilpotentDirectedCycles.Defs.HamCycle
import NilpotentDirectedCycles.Proofs.Cor7
import NilpotentDirectedCycles.Proofs.LemCoset
import NilpotentDirectedCycles.Proofs.Thm5

namespace NilpotentDirectedCycles

/-- Let `G ≠ 1` be a finite nilpotent group whose order has `t` distinct prime divisors, all greater
than `t`, and let `T` be a generating set of `G`.
* If for some prime `p` there is a homomorphism `f` from `G` to `Z_p` with `f s = 1` for all `s` in
  `T`, then the Cayley digraph (arcs `g → g * s`, `s` in `T`) has a directed Hamiltonian cycle.
* In particular the Cayley digraph has a directed Hamiltonian cycle when `|T|` is the minimum number
  of generators of `G`.

`Z_p` is additive and `1` is its generator, hence `Multiplicative` and `ofAdd`. The minimum number of
generators is Mathlib's `Group.rank`. -/
theorem thm_main {G : Type*} [Group G] [Finite G] [Nontrivial G] [Group.IsNilpotent G]
    (hprimes : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → (Nat.card G).primeFactors.card < p)
    (T : Set G) (hT : Subgroup.closure T = ⊤) :
    ((∃ p : ℕ, p.Prime ∧ ∃ f : G →* Multiplicative (ZMod p),
        ∀ s ∈ T, f s = Multiplicative.ofAdd 1) → HasHamCycle (cayleyDigraph T)) ∧
      (T.ncard = Group.rank G → HasHamCycle (cayleyDigraph T)) := by
  exact ⟨fun h => thm_5 hprimes T hT (((lem_coset hprimes T hT).out 2 0).mp h),
    cor_7 hprimes T hT⟩

end NilpotentDirectedCycles
