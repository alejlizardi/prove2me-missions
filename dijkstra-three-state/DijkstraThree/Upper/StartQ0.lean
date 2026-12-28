import DijkstraThree.Upper.StartId

namespace DijkstraThree.Up

/-- The start for `q = 0`: `F ≥ 0`, and `U + h[x = L] ≤ F(n,0)` by (7) and (L4). -/
theorem up_start_q0 (β : ℚ) (x : Sym) (s N p h ζ2 : ℤ) (r : ℚ)
    (hs : (x = .L ∧ s = (1 + p) % 3) ∨ (x = .R ∧ s = (-1 + p) % 3)) (hN : 1 + p + h = N)
    (hN8 : 8 ≤ N) (hp : 0 ≤ p) (hh : 0 ≤ h) (H : Pot.FLe β N (tau x s) 0 h ζ2 r) :
    U x s N p 0 h + (if x = .L then (h : ℚ) else 0) ≤ r + Fh N 0 := by
  have h1 := up_start_id x s N p 0 h (by simpa using hs) (by omega) 0
  have hτ : 0 ≤ tau x s ∧ tau x s ≤ 3 := by
    unfold tau; split <;> (try split_ifs) <;> omega
  generalize tau x s = τ at h1 hτ H
  have hN' : (8 : ℚ) ≤ N := by exact_mod_cast hN8
  have hh' : (0 : ℚ) ≤ h := by exact_mod_cast hh
  have hhN : (h : ℚ) + 1 ≤ N := by exact_mod_cast (by omega : h + 1 ≤ N)
  have hr : 0 ≤ r := by
    rcases H with H | ⟨m, e, Z2, ⟨a1, a2, a3, -, -⟩, H⟩
    · have h2 : (0 : ℚ) ≤ τ := by exact_mod_cast hτ.1
      have h3 : Pot.w N τ 0 h ≤ 0 := by unfold Pot.w; push_cast; linarith
      unfold Pot.CAP at H
      rw [max_eq_right h3] at H
      nlinarith
    · obtain rfl : m = 0 := by omega
      obtain rfl : e = 0 := by omega
      rw [Pot.val_zero, Pot.C_eq] at H
      have := Pot.E_nonneg τ (0 - 2 * 0) (h + 0) Z2
      generalize Pot.E τ (0 - 2 * 0) (h + 0) Z2 = y at H this
      push_cast at H; linarith
  have h4 : (if x = .L then (h : ℚ) else 0) ≤ h := by split_ifs <;> linarith
  have h5 : gBase N τ (2 * 0 - 2 * h - 6 * 0 - τ) - (h : ℚ) ^ 2 + h ≤ Fh N 0 := by
    have h6 := Fh_neg N (2 * 0 - 2 * h - 6 * 0 - τ) (by omega) (by omega)
    have h8 := mul_nonneg hh' (sub_nonneg.2 hN')
    unfold gBase
    obtain ⟨h7, h7'⟩ := hτ
    clear h1 H h4 hr
    unfold Fh at *
    interval_cases τ <;> norm_num [Pot.par, k0] at h6 ⊢ <;> nlinarith
  have h6 : Pot.C N τ 0 h 0 = 0 := by rw [Pot.C_eq]; simp
  linarith

end DijkstraThree.Up
