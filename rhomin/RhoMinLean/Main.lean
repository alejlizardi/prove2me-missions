/-
# Headline: ⌈log₂(n + 1)⌉ ≤ ρ_min(n) ≤ 16 log₂ n   (n ≥ 2)

Stated without logarithms:
* `lower_bound` (Theorem LOG, REACH §4.1): every σ ∈ S_n, n ≥ 1, has n + 1 ≤ 2^ρ(σ).
* `upper_bound` (Theorem NEST (iii), NEST §6): every n ≥ 2 has some σ ∈ S_n with 2^ρ(σ) ≤ n^16
  (proved via `upper_bound14`: 2^ρ(σ) ≤ n^14).
* `rhoMin_bounds`: both, for ρ_min(n) = min over σ ∈ S_n of ρ(σ).
Their axioms are printed at the end of this file.
-/
import RhoMinLean.Lower
import RhoMinLean.Every
import Mathlib.Data.Nat.Log

namespace RhoMin

theorem lower_bound {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) : n + 1 ≤ 2 ^ rho σ :=
  lower_bound' hn σ

theorem upper_bound {n : ℕ} (hn : 2 ≤ n) : ∃ σ : Equiv.Perm (Fin n), 2 ^ rho σ ≤ n ^ 16 := by
  obtain ⟨σ, hσ⟩ := upper_bound14 hn
  exact ⟨σ, hσ.trans (Nat.pow_le_pow_right (by omega) (by decide))⟩

/-- Both bounds on ρ_min(n). -/
theorem rhoMin_bounds {n : ℕ} (hn : 2 ≤ n) : n + 1 ≤ 2 ^ rhoMin n ∧ 2 ^ rhoMin n ≤ n ^ 16 := by
  obtain ⟨σ, hσ⟩ := exists_rhoMin n
  obtain ⟨τ, hτ⟩ := upper_bound hn
  refine ⟨hσ ▸ lower_bound (by omega) σ, ?_⟩
  exact le_trans (Nat.pow_le_pow_right (by decide : 2 > 0) (rhoMin_le τ)) hτ

/-- The lower bound in the form ⌈log₂(n + 1)⌉ ≤ ρ_min(n). -/
theorem clog_le_rhoMin {n : ℕ} (hn : 2 ≤ n) : Nat.clog 2 (n + 1) ≤ rhoMin n :=
  (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).2 (rhoMin_bounds hn).1

end RhoMin

#print axioms RhoMin.lower_bound
#print axioms RhoMin.upper_bound
#print axioms RhoMin.rhoMin_bounds
#print axioms RhoMin.clog_le_rhoMin
