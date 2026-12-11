/-
# Lemma R (Reach) and Theorem LOG (REACH §1, §4.1)
-/
import RhoMinLean.ClaimB
import RhoMinLean.Count

namespace RhoMin

variable {n : ℕ}

/-- **Lemma R.** From position 0, every other vertex is the end of a PC path whose first edge is a
V-edge (Claim B, then Claim A). -/
theorem reach (σ : Equiv.Perm (Fin n)) (o : Fin n) (ho : o.val = 0) (t : Fin n) (ht : t ≠ o) :
    ∃ l : List (Fin n), (o :: l).Nodup ∧ Alt σ true (o :: l) ∧
      (o :: l).getLast (List.cons_ne_nil _ _) = t := by
  have ht0 : t.val ≠ 0 := fun h => ht (Fin.ext (by rw [h, ho]))
  obtain ⟨M, hM⟩ := claimB σ ht0
  exact claimA σ t o ho ht M hM

/-- **Theorem LOG.** n + 1 ≤ 2^ρ(σ) for every σ ∈ S_n, n ≥ 1. -/
theorem lower_bound' {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) : n + 1 ≤ 2 ^ rho σ :=
  log_of_reach σ ⟨0, hn⟩ true (reach σ ⟨0, hn⟩ rfl)

end RhoMin
