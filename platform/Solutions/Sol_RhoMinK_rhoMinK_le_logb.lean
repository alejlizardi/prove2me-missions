import Definitions.Def_RhoMinK_Basic
import Theorems.Thm_RhoMinK_rhoMinK_mul_le_of_pow_lt
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open RhoMinK in
theorem solution (k n : ℕ) (hk : 3 ≤ k) (hn : 2 ≤ n) :
    (rhoMinK k n : ℝ) ≤ (12 * 2 ^ k - 4) * Real.logb 2 n := by
  have h8 : (8 : ℝ) ≤ 2 ^ k := by
    have : (2 : ℝ) ^ 3 ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
    norm_num at this; exact this
  set lam : ℝ := 12 * 2 ^ k - 4 with hlam
  have hlam0 : 0 < lam := by rw [hlam]; linarith
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  set x : ℝ := Real.logb 2 n with hx
  have hx0 : 0 < x := Real.logb_pos (by norm_num) hn1
  have hcast : (((12 * 2 ^ k - 4 : ℕ)) : ℝ) = lam := by
    have h4 : 4 ≤ 12 * 2 ^ k := by
      have := Nat.one_le_two_pow (n := k); omega
    rw [Nat.cast_sub h4, hlam]; push_cast; ring
  -- for every q: ρ q ≤ λ (q x + 1)
  have key : ∀ q : ℕ, (rhoMinK k n : ℝ) * q ≤ lam * (q * x + 1) := by
    intro q
    have hqx : 0 ≤ (q : ℝ) * x := mul_nonneg (Nat.cast_nonneg q) hx0.le
    set p : ℕ := ⌊(q : ℝ) * x⌋₊ + 1 with hp
    have hp1 : (q : ℝ) * x < p := by rw [hp]; push_cast; exact Nat.lt_floor_add_one _
    have hp2 : (p : ℝ) ≤ q * x + 1 := by
      rw [hp]; push_cast; linarith [Nat.floor_le hqx]
    have hpow : n ^ q < 2 ^ p := by
      have hnx : (n : ℝ) = (2 : ℝ) ^ x :=
        (Real.rpow_logb (by norm_num) (by norm_num) (by linarith)).symm
      have : ((n ^ q : ℕ) : ℝ) < ((2 ^ p : ℕ) : ℝ) := by
        push_cast
        rw [hnx, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast (2 : ℝ) p]
        exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
      exact_mod_cast this
    have h := rhoMinK_mul_le_of_pow_lt k n hk hn p q hpow
    have hc : ((rhoMinK k n * q : ℕ) : ℝ) ≤ (((12 * 2 ^ k - 4) * p : ℕ) : ℝ) := by exact_mod_cast h
    rw [Nat.cast_mul, Nat.cast_mul, hcast] at hc
    calc (rhoMinK k n : ℝ) * q ≤ lam * p := hc
      _ ≤ lam * (q * x + 1) := mul_le_mul_of_nonneg_left hp2 hlam0.le
  by_contra hcon
  rw [not_le] at hcon
  set ε : ℝ := (rhoMinK k n : ℝ) - lam * x with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  obtain ⟨q, hq⟩ := exists_nat_gt (lam / ε)
  have h1 := key q
  have h2 : lam < q * ε := by rwa [div_lt_iff₀ hε0] at hq
  have : (q : ℝ) * ε ≤ lam := by rw [hε]; nlinarith
  linarith
