import FMS1.Cycbp.Sylvester
import Mathlib.Tactic.LinearCombination

/-!
# Proof of `evl.not_inSig_Fp`: `F'(k−2,k) = k²/2 − 3k + 2` is not in `Σ` (even `k`)
-/

namespace Cycbp

theorem not_inSig_Fp {k : ℕ} (hk : 4 ≤ k) (heven : Even k) {X : ℤ}
    (hX : 2 * X = (k : ℤ) ^ 2 - 6 * k + 4) : ¬ InSig k X := by
  rintro ⟨α, β, hrep⟩
  obtain ⟨m, rfl⟩ := heven
  push_cast at hX hrep
  have hm : (2 : ℤ) ≤ m := by omega
  have hα : (0 : ℤ) ≤ α := by positivity
  have hβ : (0 : ℤ) ≤ β := by positivity
  -- m² − 3m + 1 = α(m−1) + βm, so β + 1 = (m−1)(m−2−α−β)
  have hc : (β : ℤ) + 1 = ((m : ℤ) - 1) * ((m : ℤ) - 2 - α - β) := by
    have h2 : 4 * ((β : ℤ) + 1) = 4 * (((m : ℤ) - 1) * ((m : ℤ) - 2 - α - β)) := by
      linear_combination hX - 2 * hrep
    linarith
  have hc1 : (1 : ℤ) ≤ (m : ℤ) - 2 - α - β := by
    by_contra h
    push Not at h
    nlinarith
  nlinarith

end Cycbp
