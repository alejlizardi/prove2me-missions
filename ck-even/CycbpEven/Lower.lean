/-
# The logarithmic lower bound for every `n`

The published FMS I proof gives a graph on `n` vertices with running time at least `rE n k` for
`n ≥ 2k³` (`exists_rE_le_runTime`). Its construction `PD ℓ` only needs `k² ≤ ℓ`; here the arithmetic
is redone under the hypothesis `5 ≤ rE n k`, which covers every `n` for which the logarithmic term
of the even formula exceeds the constant `k/2 + 1` when `k = 6`, and more than that when `k ≥ 8`.

Source: CT-EVEN, FINDINGS R1.5 (Proposition E6), which cites Part I Section 5.

Status: 0 `sorry`, 0 `axiom`.
-/
import FMS1.Support.Even.Lower

namespace Cycbp

theorem ellE_arith' {n k : ℕ} (hk : 6 ≤ k) (heven : Even k) (hn : k ≤ n)
    (hP : 3 * k ^ 2 ≤ (k - 1) ^ (rE n k - 1)) :
    k ^ 2 ≤ ellE n k ∧ ellE n k + 3 ≤ n ∧ 2 ≤ rE n k ∧
      2 * ellE n k + k ^ 2 = (k - 1) ^ (rE n k - 1) + 5 * k - 5 := by
  obtain ⟨b, rfl⟩ : ∃ b, k = b + 1 := ⟨k - 1, by omega⟩
  have hb1 : 1 < b := by omega
  have hbsub : b + 1 - 1 = b := by omega
  have hbodd : b % 2 = 1 := by obtain ⟨m, hm⟩ := heven; omega
  have hsq2 : (b + 1) ^ 2 % 2 = 0 := by
    obtain ⟨m, hm⟩ := heven
    rw [hm, show (m + m) ^ 2 = 2 * (2 * m * m) by ring]
    omega
  have hsq6 : 6 * (b + 1) ≤ (b + 1) ^ 2 := by
    rw [show (b + 1) ^ 2 = (b + 1) * (b + 1) by ring]
    exact Nat.mul_le_mul_right _ hk
  have h5 : 5 * (b + 1) ≤ 2 * n + (b + 1) ^ 2 := by omega
  have hrdef : rE n (b + 1) = Nat.clog b (2 * n + (b + 1) ^ 2 - 5 * (b + 1)) := by
    simp only [rE, hbsub]
  have hA1 : 1 < 2 * n + (b + 1) ^ 2 - 5 * (b + 1) := by omega
  have hup := Nat.le_pow_clog hb1 (2 * n + (b + 1) ^ 2 - 5 * (b + 1))
  have hlow := Nat.pow_pred_clog_lt_self hb1 hA1
  have hr2 : 2 ≤ Nat.clog b (2 * n + (b + 1) ^ 2 - 5 * (b + 1)) :=
    (Nat.lt_clog_iff_pow_lt hb1).mpr (by rw [pow_one]; omega)
  rw [Nat.pred_eq_sub_one] at hlow
  have hellE : ellE n (b + 1) = (b ^ (rE n (b + 1) - 1) + 5 * (b + 1) - 5 - (b + 1) ^ 2) / 2 := by
    simp only [ellE, hbsub]
  rw [hbsub, hrdef] at hP
  rw [hellE, hbsub, hrdef]
  generalize Nat.clog b (2 * n + (b + 1) ^ 2 - 5 * (b + 1)) = r at hup hlow hr2 hP ⊢
  have hPodd : b ^ (r - 1) % 2 = 1 := by
    rw [Nat.pow_mod, hbodd, Nat.one_pow]
  generalize b ^ (r - 1) = P at hlow hPodd hP ⊢
  generalize (b + 1) ^ 2 = S at hsq2 hP hlow h5 hA1 hsq6 ⊢
  refine ⟨by omega, by omega, hr2, by omega⟩

theorem three_sq_le_pow {k j : ℕ} (hk : 6 ≤ k) (hj : 4 ≤ j) : 3 * k ^ 2 ≤ (k - 1) ^ j := by
  obtain ⟨a, rfl⟩ : ∃ a, k = a + 6 := ⟨k - 6, by omega⟩
  have h4 : 3 * (a + 6) ^ 2 ≤ (a + 6 - 1) ^ 4 := by
    rw [show a + 6 - 1 = a + 5 by omega]
    have : 3 * (a + 6) ^ 2 + (a ^ 4 + 20 * a ^ 3 + 147 * a ^ 2 + 464 * a + 517) = (a + 5) ^ 4 := by
      ring
    omega
  exact le_trans h4 (Nat.pow_le_pow_right (by omega) hj)

/-- For even `k ≥ 6` and `n ≥ k` with `rE n k ≥ 5`, some graph on `n` vertices has running time at
least `rE n k`. -/
theorem exists_rE_le_runTime_even {k n : ℕ} (hk : 6 ≤ k) (heven : Even k) (hn : k ≤ n)
    (hr : 5 ≤ rE n k) : ∃ G : SimpleGraph (Fin n), rE n k ≤ runTime k G := by
  obtain ⟨h1, h2, h3, h4⟩ := ellE_arith' hk heven hn (three_sq_le_pow hk (by omega))
  refine ⟨(PD (ellE n k)).map (Fin.castLEEmb h2), ?_⟩
  rw [runTime_map]
  exact pd_runTime_ge (by omega) heven h1 h3 h4

end Cycbp
