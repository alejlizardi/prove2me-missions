import NilpotentDirectedCycles.Defs.FrattiniQuot

/-! `V(K)` is commutative for a finite nilpotent group `K`. -/

namespace NilpotentDirectedCycles

/-- For a finite nilpotent group `K` the quotient `V(K) = K / Φ(K)` is commutative. -/
theorem frattiniQuot_mul_comm {K : Type*} [Group K] [Finite K] [Group.IsNilpotent K]
    (a b : FrattiniQuot K) : a * b = b * a := by
  have hfact : ∀ p : (Nat.card K).primeFactors, Fact (p : ℕ).Prime :=
    fun p => ⟨Nat.prime_of_mem_primeFactors p.2⟩
  obtain ⟨e, -⟩ := frattiniQuot_decomp
    (fun p : (Nat.card K).primeFactors => (default : Sylow (p : ℕ) K))
  apply e.injective
  rw [map_mul, map_mul]
  funext p
  exact mul_comm (e a p) (e b p)

end NilpotentDirectedCycles
