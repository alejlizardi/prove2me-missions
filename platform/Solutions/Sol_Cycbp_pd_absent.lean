import Definitions.Def_Cycbp_PathFn
import Definitions.Def_FMS1_Even_Lower_PD
import Definitions.Def_FMS1_Even_Lower_StepOdd
import Theorems.Thm_Cycbp_pd_linv
import Theorems.Thm_Cycbp_final_arith
import Mathlib.Tactic.LinearCombination

namespace Cycbp

theorem pidx_pdV (ℓ : ℕ) : pidx ℓ (pdV ℓ) = ℓ := by simp [pidx, pdV]

theorem pidx_pdW (ℓ : ℕ) : pidx ℓ (pdW ℓ) = ℓ := by simp [pidx, pdW]

end Cycbp

open Cycbp

theorem solution {k ℓ r : ℕ} (hk : 4 ≤ k) (heven : Even k) (hℓ : k - 1 ≤ ℓ) (hr : 2 ≤ r)
    (harith : 2 * ℓ + k ^ 2 = (k - 1) ^ (r - 1) + 5 * k - 5) :
    ¬ (proc k (PD ℓ) (r - 1)).Adj (pdV ℓ) (pdW ℓ) := by
  intro hadj
  have hinv := pd_linv hk heven hℓ (by omega) hadj
  rw [pidx_pdV, pidx_pdW] at hinv
  obtain ⟨lam, mu, bet, del, alp, gam, ha, hg, hl, e1, e2⟩ :=
    hinv.2 (by rw [Nat.even_iff]; omega)
  have hodd : Odd ((k - 1) ^ (r - 1 - 1)) := by
    apply Odd.pow
    obtain ⟨m, hm⟩ := heven
    exact ⟨m - 1, by omega⟩
  obtain ⟨M, hM⟩ := hodd
  have hpow : (k - 1) ^ (r - 1) = (k - 1) * (2 * M + 1) := by
    rw [← hM, show r - 1 = (r - 1 - 1) + 1 by omega, pow_succ]
    rw [show r - 1 - 1 + 1 - 1 = r - 1 - 1 by omega]; ring
  rw [hpow] at harith
  obtain ⟨K, rfl⟩ : ∃ K, k = K + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at harith
  have h5 : 5 * (K + 1) - 5 = 5 * K := by omega
  have harith' : 2 * ℓ + (K + 1) ^ 2 = K * (2 * M + 1) + 5 * K := by
    rw [← h5]; omega
  have hell : 2 * (ℓ : ℤ) = (((K + 1 : ℕ) : ℤ) - 1) * (2 * M + 1) + 5 * ((K + 1 : ℕ) : ℤ) - 5
      - ((K + 1 : ℕ) : ℤ) ^ 2 := by
    have := congrArg (fun n : ℕ => (n : ℤ)) harith'
    push_cast at this ⊢
    linarith
  rcases le_or_gt lam M with hlam | hlam
  · exact final_arith hk heven ha hlam hell e1
  · have hmu : mu ≤ M := by omega
    exact final_arith hk heven hg hmu hell e2
