import DijkstraThree.Pot.QLemmas

/-!
# Proposition 4: event F, and the inequality `FIneq`
-/

namespace DijkstraThree.Pot

theorem p4_F_cap (N τ q h : ℤ) (hτ : τ ≤ 2) (hN : q + h ≤ N - 1) :
    CAP N τ q h ≤ (N : ℚ) + h - 2 * q + 3 + CAP N (τ + 1) (q - 1) h := by
  have hτq : (τ : ℚ) ≤ 2 := by exact_mod_cast hτ
  have hNq : (q : ℚ) + h ≤ N - 1 := by exact_mod_cast hN
  have hw : w N (τ + 1) (q - 1) h = w N τ q h - 3 / 2 := by unfold w; push_cast; ring
  have hw1 : 2 - 3 / 2 * w N τ q h ≤ (N : ℚ) + h - 2 * q + 3 := by unfold w; linarith
  unfold CAP
  rw [hw]
  generalize w N τ q h = x at *
  rcases max_cases x 0 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases max_cases (x - 3 / 2) 0 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h1, h3] <;>
    nlinarith [sq_nonneg (x - 3 / 2)]

theorem p4_F (β : ℚ) (N τ q h ζ2 ζ2' : ℤ) (cost r : ℚ)
    (hF : FIneq β N) (hτ : τ = 1 ∨ τ = 2) (hq : 1 ≤ q)
    (hh : 0 ≤ h) (hN : q + h ≤ N - 1) (hζ : ζ2' ≤ ζ2) (hc : (N : ℚ) + h - 2 * q + 3 ≤ cost)
    (H : FLe β N (τ + 1) (q - 1) h ζ2' r) : FLe β N τ q h ζ2 (cost + r) := by
  have hNq : (q : ℚ) + h ≤ N - 1 := by exact_mod_cast hN
  rcases H with H | ⟨m, e, Z2, ⟨h1, h2, h3, h4, h5⟩, H⟩
  · have := p4_F_cap N τ q h (by omega) hN
    exact Or.inl (by linarith)
  have hmq : (0 : ℚ) ≤ m := by exact_mod_cast h1
  have hC : C N (τ + 1) (q - 1) h m = C N τ q h m + 6 * m := by
    rw [C_eq, C_eq]; push_cast; ring
  rcases h2 with rfl | rfl
  · rw [val_zero] at H
    rcases hF τ q h m hτ hh h1 (by omega) hN with hA | hB
    · refine Or.inr ⟨m, 1, Z2, ⟨h1, Or.inr rfl, by omega, by omega, by omega⟩, ?_⟩
      rw [val_one, show q - 2 * m - 1 = q - 1 - 2 * m by ring]
      linarith
    · have hE := E_lower (τ + 1) (q - 1 - 2 * m) (h + m) Z2 (by omega) (by omega) (by omega)
        (by omega)
      push_cast at hE
      exact Or.inl (by linarith)
  · rw [val_one] at H
    refine Or.inr ⟨m + 1, 0, Z2 + 2, ⟨by omega, Or.inl rfl, by omega, by omega, by omega⟩, ?_⟩
    have hE : E τ (q - 2 * (m + 1)) (h + (m + 1)) (Z2 + 2) =
        E (τ + 1 + 1) (q - 1 - 2 * m - 1) (h + m) Z2 := by
      rw [← E_shift]; exact E_congr (by ring) (by ring) (by ring) (by ring)
    have hC1 : C N τ q h (m + 1) = C N τ q h m + (N + 3 * h - 3 * q + 5 + 3 * τ + 9 * m) := by
      rw [C_eq, C_eq]; push_cast; ring
    have a1 := c'_ge1 β N (τ + 1) (q - 1 - 2 * m) (h + m)
    rw [val_zero, hE, hC1]
    rcases hτ with rfl | rfl <;> norm_num [kap] at a1 hC H ⊢ <;> linarith

/-- The first term of `c'` in `FIneq` is never the obstacle. -/
theorem fIneq_first (N τ q h m : ℤ) (hτ : τ = 1 ∨ τ = 2) (hm : 0 ≤ m) (hN : q + h ≤ N - 1) :
    ((N : ℚ) + 3 * ((h + m : ℤ) : ℚ) - 3 * ((q - 2 * m : ℤ) : ℚ) + 5 + 3 * τ) / 2 + kap τ ≤
      (N : ℚ) + h - 2 * q + 3 + 6 * m := by
  have hNq : (q : ℚ) + h ≤ N - 1 := by exact_mod_cast hN
  have hmq : (0 : ℚ) ≤ m := by exact_mod_cast hm
  rcases hτ with rfl | rfl <;> norm_num [kap] <;> linarith

theorem fIneq_35 (N : ℤ) (hN : 8 ≤ N) : FIneq (3 / 5) N := by
  intro τ q h m hτ hh hm hq hqh
  have hN8 : (8 : ℚ) ≤ N := by exact_mod_cast hN
  have hNq : (q : ℚ) + h ≤ N - 1 := by exact_mod_cast hqh
  have hmq : (0 : ℚ) ≤ m := by exact_mod_cast hm
  have hhq : (0 : ℚ) ≤ h := by exact_mod_cast hh
  by_cases hs : 3 * q ≤ N + 12 * m + 7
  · left
    have hs' : 3 * (q : ℚ) ≤ N + 12 * m + 7 := by exact_mod_cast hs
    refine c'_le (fIneq_first N τ q h m hτ hm hqh) ?_
    rcases hτ with rfl | rfl <;> norm_num [lam] <;> linarith
  · right
    have hs' : (N : ℚ) + 12 * m + 8 ≤ 3 * q := by
      exact_mod_cast (by omega : N + 12 * m + 8 ≤ 3 * q)
    have h1 := p4_F_cap N τ q h (by omega) hqh
    have h2 : CAP N (τ + 1) (q - 1) h ≤ 11 / 200 * (N : ℚ) ^ 2 := by
      unfold CAP; nlinarith [sq_nonneg (max (w N (τ + 1) (q - 1) h) 0)]
    have hτ1 : (1 : ℚ) ≤ τ := by exact_mod_cast (by omega : (1 : ℤ) ≤ τ)
    have hm6 : 6 * (m : ℚ) ≤ N := by linarith
    -- the lower bound at `h = 0`, `τ = 1`
    have h3 : (m : ℚ) * (N - 3 * q + 14) + 9 * m * (m - 1) / 2 ≤ C N (τ + 1) (q - 1) h m := by
      rw [C_eq]; push_cast
      nlinarith [mul_nonneg hmq hhq, mul_nonneg hmq (sub_nonneg.2 hτ1)]
    have h4 : 11 / 200 * (N : ℚ) ^ 2 ≤ (m : ℚ) * (N - 3 * q + 14) + 9 * m * (m - 1) / 2
        + (3 / 4 * ((q : ℚ) - 1 - 2 * m) ^ 2 - 3 / 2 * ((q : ℚ) - 1 - 2 * m)) := by
      obtain ⟨d, hd⟩ : ∃ d : ℚ, (q : ℚ) = N / 3 + 4 * m + 7 / 3 + d := ⟨q - (N / 3 + 4 * m + 7 / 3), by ring⟩
      have hd0 : 0 ≤ d := by linarith
      rw [hd]
      nlinarith [mul_nonneg hd0 hd0, mul_nonneg hd0 (by linarith : (0 : ℚ) ≤ N),
        mul_nonneg hmq (sub_nonneg.2 hm6), mul_nonneg hmq (by linarith : (0 : ℚ) ≤ N),
        mul_self_nonneg ((N : ℚ) - 8)]
    linarith

theorem fIneq_check : ∀ p ∈ [((70 : ℤ), (27 : ℤ)), (64, 38), (64, 41), (64, 44)],
    ∀ t ∈ [(1 : ℤ), 2], ∀ q : ℕ, q < 45 → ∀ m : ℕ, m < 23 → 2 * m + 1 ≤ q → (q : ℤ) + 1 ≤ p.2 →
      0 ≤ fA p.1 p.2 t q m - (2 * p.1 - 100) * (p.2 - 1 - q) ∨ 0 ≤ fB p.2 t q m ∨
        0 ≤ (2 * p.1 - 100) * fB p.2 t q m + 200 * (3 * m + 1) * fA p.1 p.2 t q m := by
  decide +kernel

/-- From the finite check to `FIneq`. -/
theorem fIneq_of_check (b N : ℤ) (hb : 50 < b) (hN : N ≤ 44)
    (hp : (b, N) ∈ [((70 : ℤ), (27 : ℤ)), (64, 38), (64, 41), (64, 44)]) :
    FIneq ((b : ℚ) / 100) N := by
  intro τ q h m hτ hh hm hq hqh
  have hck := fIneq_check (b, N) hp τ (by rcases hτ with rfl | rfl <;> simp) q.toNat (by omega)
    m.toNat (by omega) (by omega) (by simp only; omega)
  rw [Int.toNat_of_nonneg hm, Int.toNat_of_nonneg (by omega : 0 ≤ q)] at hck
  simp only at hck
  have hmh : 0 ≤ m * h := mul_nonneg hm hh
  have key : 0 ≤ fA b N τ q m - (2 * b - 100) * h ∨ 0 ≤ fB N τ q m + 200 * (3 * m + 1) * h := by
    rcases hck with hA | hB | hAB
    · left; nlinarith
    · right; nlinarith
    · by_contra hcon
      push Not at hcon
      obtain ⟨c1, c2⟩ := hcon
      have d1 := mul_pos_of_neg_of_neg c2 (by omega : -(2 * b - 100) < 0)
      have d2 := mul_pos_of_neg_of_neg c1 (by omega : -(200 * (3 * m + 1)) < 0)
      nlinarith
  rcases key with hA | hB
  · left
    refine c'_le (fIneq_first N τ q h m hτ hm hqh) ?_
    have hA' : (0 : ℚ) ≤ ((fA b N τ q m - (2 * b - 100) * h : ℤ) : ℚ) := by exact_mod_cast hA
    unfold fA at hA'
    rcases hτ with rfl | rfl <;> norm_num [lam] at hA' ⊢ <;> linarith
  · right
    have hB' : (0 : ℚ) ≤ ((fB N τ q m + 200 * (3 * m + 1) * h : ℤ) : ℚ) := by exact_mod_cast hB
    unfold fB at hB'
    push_cast at hB'
    have h2 : CAP N τ q h ≤ 11 / 200 * (N : ℚ) ^ 2 := by
      unfold CAP; nlinarith [sq_nonneg (max (w N τ q h) 0)]
    rw [C_eq]
    push_cast
    linarith

theorem fIneq_70 : FIneq (7 / 10) 27 := by
  have := fIneq_of_check 70 27 (by norm_num) (by norm_num) (by simp)
  norm_num at this
  exact this

theorem fIneq_64 (N : ℤ) (hN : N = 38 ∨ N = 41 ∨ N = 44) : FIneq (16 / 25) N := by
  have := fIneq_of_check 64 N (by norm_num) (by omega) (by rcases hN with rfl | rfl | rfl <;> simp)
  norm_num at this
  exact this

end DijkstraThree.Pot
