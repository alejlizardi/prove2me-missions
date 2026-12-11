import Definitions.Def_Cycbp_ChordBase
import Theorems.Thm_Cycbp_emod_inj

open Cycbp
set_option linter.unusedSimpArgs false
open SimpleGraph
universe u
variable {k : ℕ}

theorem solution (hk2 : 2 ≤ k) {j : ℕ} (hjk : j < k) (u v : Fin k) :
    (Jg k j).Adj (sigF (by omega) j u) (sigF (by omega) j v) ↔ (Jg k j).Adj u v := by
  have hk : 0 < k := by omega
  have hu := u.isLt
  have hv := v.isLt
  have key : ∀ w : Fin k, ((sigF hk j w).val = 0 ↔ w.val = j) ∧ ((sigF hk j w).val = j ↔ w.val = 0) := by
    intro w
    have hw := w.isLt
    have e := sigF_val hk j w
    constructor
    · constructor
      · intro h0
        rw [h0] at e
        have := emod_inj hk (lo := (j : ℤ) - k + 1) (x := (j : ℤ) - w.val) (y := 0)
          (by omega) (by omega) (by omega) (by omega) (by rw [← e]; simp)
        omega
      · intro h0
        rw [h0, sub_self, Int.zero_emod] at e
        omega
    · constructor
      · intro h0
        rw [h0] at e
        have := emod_inj hk (lo := (j : ℤ) - k + 1) (x := (j : ℤ) - w.val) (y := j)
          (by omega) (by omega) (by omega) (by omega)
          (by rw [← e, Int.emod_eq_of_lt (by omega) (by omega)])
        omega
      · intro h0
        rw [h0, Nat.cast_zero, sub_zero, Int.emod_eq_of_lt (by omega) (by omega)] at e
        omega
  have d1 : (((sigF hk j v).val : ℤ) - (sigF hk j u).val) % k = ((u.val : ℤ) - v.val) % k := by
    rw [sigF_val, sigF_val, ← Int.sub_emod]; ring_nf
  have d2 : (((sigF hk j u).val : ℤ) - (sigF hk j v).val) % k = ((v.val : ℤ) - u.val) % k := by
    rw [sigF_val, sigF_val, ← Int.sub_emod]; ring_nf
  simp only [Jg, ne_eq, (sigF_inj hk j).eq_iff, d1, d2, (key u).1, (key u).2, (key v).1, (key v).2]
  tauto
