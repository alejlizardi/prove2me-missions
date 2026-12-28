import DijkstraThree.Upper.LFacts

/-! # Section 7 for `n ≥ 71`: the bounds `g0`, `g1`, `gC` are at most `L(n)` -/

namespace DijkstraThree.Up

/-- `τ` odd, any `a`: `F(n,a) - (N-a-1/2)/2 + 1/8 ≤ L(n)`. -/
theorem odd_le (n : ℕ) (hn : 71 ≤ n) (l : ℚ) (hl : IsL n l) (A : ℤ) :
    Fh ((n : ℤ) - 1) A - 1 / 2 * ((n : ℚ) - 1 - (A : ℚ) / 2 - 1 / 2) + 1 / 8 ≤ l := by
  have hn' : (71 : ℚ) ≤ n := by exact_mod_cast hn
  refine le_trans ?_ (up_L3 n hn l hl)
  unfold Fh; push_cast
  nlinarith [sq_nonneg (21 * (A : ℚ) - (2 * n + 20))]

/-- `a ≤ 0`: `gBase ≤ L(n)`. -/
theorem neg_le (n : ℕ) (hn : 71 ≤ n) (l : ℚ) (hl : IsL n l) (τ A : ℤ)
    (ho : Occ ((n : ℤ) - 1) τ A) (hA : A ≤ 0) : gBase ((n : ℤ) - 1) τ A ≤ l := by
  obtain ⟨h0, h3, -, -, -, h5⟩ := ho
  have hn' : (71 : ℚ) ≤ n := by exact_mod_cast hn
  have h1 := Fh_neg ((n : ℤ) - 1) A (by omega) hA
  have h2 := (up_L1 n hn l hl).2
  have hA' : (A : ℚ) ≤ 0 := by exact_mod_cast hA
  rcases Int.emod_two_eq_zero_or_one τ with ht | ht
  · linarith [gBase_even _ τ A h0 h3 ht h5]
  · have := gBase_odd _ τ A h0 h3 ht h5
    push_cast at this
    linarith

/-- Section 7, options `(m,0,Z)`, `n ≥ 71`. -/
theorem up_g0_large (n : ℕ) (hn : 71 ≤ n) (l : ℚ) (hl : IsL n l) (τ A : ℤ)
    (ho : Occ ((n : ℤ) - 1) τ A) : g0 ((n : ℤ) - 1) τ A ≤ l := by
  unfold g0
  split_ifs with hA
  · obtain ⟨h0, h3, h6, h7, -, h5⟩ := ho
    have hm := le_max_right 0 (3 * ((A : ℚ) / 2) * ((A : ℚ) / 2 - 1) + Pot.par τ)
    rcases Pot.parity 0 τ with ⟨ht, hp, -⟩ | ⟨ht, hp, -⟩ <;> rw [hp] at hm ⊢
    · have h := gBase_odd _ τ A h0 h3 ht h5
      have := odd_le n hn l hl A
      push_cast at h
      linarith
    · have h := gBase_even _ τ A h0 h3 ht h5
      have := (up_L1 n hn l hl).1 A (by omega) h6
      linarith
  · have := neg_le n hn l hl τ A ho (by omega)
    linarith

/-- Section 7, options `(m,1,Z)`, `τ` even, `n ≥ 71`, `β = 3/5`. -/
theorem up_g1_even (n : ℕ) (hn : 71 ≤ n) (l : ℚ) (hl : IsL n l) (τ A : ℤ)
    (ho : Occ ((n : ℤ) - 1) τ A) (hτ : τ % 2 = 0) :
    g1 (3 / 5) ((n : ℤ) - 1) τ A ≤ l := by
  have hneg := neg_le n hn l hl τ A ho
  obtain ⟨h0, h3, h6, h7, -, h5⟩ := ho
  have hn' : (71 : ℚ) ≤ n := by exact_mod_cast hn
  have h5' : (A : ℚ) ≤ 2 * (n - 1) - 2 - τ := by exact_mod_cast h5
  have h0' : (0 : ℚ) ≤ τ := by exact_mod_cast h0
  have h := gBase_even _ τ A h0 h3 hτ h5
  have hL := (up_L1 n hn l hl).1
  unfold g1
  have hc := le_max_right (((((n : ℤ) - 1 : ℤ) : ℚ) - 3 * ((A : ℚ) / 2) + 5 + 3 * (τ : ℚ) / 2) / 2 + Pot.kap τ)
    (3 / 5 * ((((n : ℤ) - 1 : ℤ) : ℚ) - A) + Pot.lam (3 / 5) τ)
  have hl0 : Pot.lam (3 / 5) τ = 0 := by unfold Pot.lam; rw [if_neg (by omega)]
  have hp : Pot.par (τ + 1) = 3 / 4 := by unfold Pot.par; rw [if_pos (by omega)]
  generalize max (((((n : ℤ) - 1 : ℤ) : ℚ) - 3 * ((A : ℚ) / 2) + 5 + 3 * (τ : ℚ) / 2) / 2 + Pot.kap τ)
    (3 / 5 * ((((n : ℤ) - 1 : ℤ) : ℚ) - A) + Pot.lam (3 / 5) τ) = c at hc ⊢
  rw [hl0] at hc
  rw [hp]
  push_cast at hc
  split_ifs with hA
  · have hm := le_max_right 0 (3 * ((A : ℚ) / 2 - 3 / 2) * ((A : ℚ) / 2 - 5 / 2) + 3 / 4)
    have hb : gBase ((n : ℤ) - 1) τ A - max 0 (3 * ((A : ℚ) / 2 - 3 / 2) * ((A : ℚ) / 2 - 5 / 2) + 3 / 4) - c
        ≤ Fh ((n : ℤ) - 1) A + 51 / 10 * A - 12 - 3 / 5 * ((n : ℚ) - 1) := by nlinarith
    refine hb.trans ?_
    by_cases hc2 : 21 * A ≤ 2 * ((n : ℤ) + 40)
    · have hc2' : 21 * (A : ℚ) ≤ 2 * (n + 40) := by exact_mod_cast hc2
      linarith [hL A (by omega) h6]
    · have hc2' : 2 * ((n : ℚ) + 40) ≤ 21 * A := by exact_mod_cast (by omega : 2 * ((n : ℤ) + 40) ≤ 21 * A)
      have h8 := hL (A - 6) (by omega) (by omega)
      have h9 : Fh ((n : ℤ) - 1) A = Fh ((n : ℤ) - 1) (A - 6) + (n : ℚ) + 40 - 21 / 2 * A := by
        unfold Fh; push_cast; ring
      linarith
  · by_cases hA2 : A = 2
    · subst hA2
      have := hL 2 (by omega) h6
      push_cast at h hc
      linarith
    · have hA' : A ≤ 0 := by omega
      have hA'' : (A : ℚ) ≤ 0 := by exact_mod_cast hA'
      linarith [hneg hA']

/-- Section 7, options `(m,1,Z)`, `τ` odd, `n ≥ 71`, `β = 3/5`. -/
theorem up_g1_odd (n : ℕ) (hn : 71 ≤ n) (l : ℚ) (hl : IsL n l) (τ A : ℤ)
    (ho : Occ ((n : ℤ) - 1) τ A) (hτ : τ % 2 = 1) :
    g1 (3 / 5) ((n : ℤ) - 1) τ A ≤ l := by
  have hneg := neg_le n hn l hl τ A ho
  obtain ⟨h0, h3, h6, h7, -, h5⟩ := ho
  have hn' : (71 : ℚ) ≤ n := by exact_mod_cast hn
  have h := gBase_odd _ τ A h0 h3 hτ h5
  have h3L := up_L3 n hn l hl
  have hL0 := (up_L1 n hn l hl).2
  unfold g1
  have hc := le_max_right (((((n : ℤ) - 1 : ℤ) : ℚ) - 3 * ((A : ℚ) / 2) + 5 + 3 * (τ : ℚ) / 2) / 2 + Pot.kap τ)
    (3 / 5 * ((((n : ℤ) - 1 : ℤ) : ℚ) - A) + Pot.lam (3 / 5) τ)
  have hl0 : Pot.lam (3 / 5) τ = 6 / 5 := by unfold Pot.lam; rw [if_pos hτ]; norm_num
  have hp : Pot.par (τ + 1) = 0 := by unfold Pot.par; rw [if_neg (by omega)]
  generalize max (((((n : ℤ) - 1 : ℤ) : ℚ) - 3 * ((A : ℚ) / 2) + 5 + 3 * (τ : ℚ) / 2) / 2 + Pot.kap τ)
    (3 / 5 * ((((n : ℤ) - 1 : ℤ) : ℚ) - A) + Pot.lam (3 / 5) τ) = c at hc ⊢
  rw [hl0] at hc
  rw [hp]
  push_cast at hc h
  split_ifs with hA
  · have hm := le_max_right 0 (3 * ((A : ℚ) / 2 - 3 / 2) * ((A : ℚ) / 2 - 5 / 2) + 0)
    have hb : gBase ((n : ℤ) - 1) τ A - max 0 (3 * ((A : ℚ) / 2 - 3 / 2) * ((A : ℚ) / 2 - 5 / 2) + 0) - c
        ≤ Fh ((n : ℤ) - 1) A + 107 / 20 * A - 11 / 10 * ((n : ℚ) - 1) - 453 / 40 := by nlinarith
    refine hb.trans (le_trans ?_ h3L)
    unfold Fh; push_cast
    nlinarith [sq_nonneg (105 * (A : ℚ) - (10 * n + 406))]
  · by_cases hA2 : A = 3
    · subst hA2
      unfold Fh at h hL0; push_cast at h hc hL0
      linarith
    · by_cases hA1 : A = 1
      · subst hA1
        unfold Fh at h hL0; push_cast at h hc hL0
        linarith
      · have hA' : A ≤ 0 := by omega
        have hA'' : (A : ℚ) ≤ 0 := by exact_mod_cast hA'
        linarith [hneg hA']

/-- Section 7, `CAP`, `n ≥ 71`. -/
theorem up_gC_large (n : ℕ) (hn : 71 ≤ n) (l : ℚ) (hl : IsL n l) (τ A : ℤ)
    (ho : Occ ((n : ℤ) - 1) τ A) : gC ((n : ℤ) - 1) τ A ≤ l := by
  obtain ⟨h0, h3, h6, h7, -, h5⟩ := ho
  have hn' : (71 : ℚ) ≤ n := by exact_mod_cast hn
  have h5' : (A : ℚ) ≤ 2 * (n - 1) - 2 - τ := by exact_mod_cast h5
  have h0' : (0 : ℚ) ≤ τ := by exact_mod_cast h0
  have h3L := up_L3 n hn l hl
  have hb : gBase ((n : ℤ) - 1) τ A ≤
      Fh ((n : ℤ) - 1) A + 3 * ((A : ℚ) / 2) * ((A : ℚ) / 2 - 1) + 3 / 8 := by
    rcases Int.emod_two_eq_zero_or_one τ with ht | ht
    · linarith [gBase_even _ τ A h0 h3 ht h5]
    · have h := gBase_odd _ τ A h0 h3 ht h5
      have h1' : (1 : ℚ) ≤ τ := by exact_mod_cast (by omega : 1 ≤ τ)
      push_cast at h
      linarith
  have hm : (max ((A : ℚ) / 2 - (((n : ℤ) - 1 : ℤ) : ℚ) / 3) 0) ^ 2 ≤
      ((A : ℚ) / 2 - ((n : ℚ) - 1) / 3) ^ 2 := by
    push_cast
    rcases le_total ((A : ℚ) / 2 - ((n : ℚ) - 1) / 3) 0 with h | h
    · rw [max_eq_right h]; nlinarith [sq_nonneg ((A : ℚ) / 2 - ((n : ℚ) - 1) / 3)]
    · rw [max_eq_left h]
  unfold gC
  unfold Fh at hb h3L
  push_cast at hb h3L hm ⊢
  nlinarith [mul_nonneg (sub_nonneg.2 hn') (sub_nonneg.2 hn')]

end DijkstraThree.Up
