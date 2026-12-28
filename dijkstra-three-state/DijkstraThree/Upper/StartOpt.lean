import DijkstraThree.Upper.StartId

namespace DijkstraThree.Up

/-- (Q0): with `2r = 2u - Z2 - t`, `r ≥ u/2`, `r ≥ b = B/2 ≥ 1/2`, `Z ≤ h`: `E ≥ 3b(b-1) + (3/4)[t odd]`. -/
theorem E_ge (t u h Z2 B : ℤ) (hB : 1 ≤ B) (hu : 1 ≤ u) (h1 : Z2 ≤ 2 * h) (h2 : Z2 + t ≤ u)
    (h3 : B ≤ 2 * u - Z2 - t) :
    max 0 (3 * ((B : ℚ) / 2) * ((B : ℚ) / 2 - 1) + Pot.par t) ≤ Pot.E t u h Z2 := by
  refine max_le (Pot.E_nonneg _ _ _ _) (le_trans ?_ (Pot.raw_le_E hu))
  have a1 : (0 : ℚ) ≤ 2 * h - Z2 := by exact_mod_cast (by omega : 0 ≤ 2 * h - Z2)
  have a2 : (0 : ℚ) ≤ u - Z2 - t := by exact_mod_cast (by omega : 0 ≤ u - Z2 - t)
  have a3 : (0 : ℚ) ≤ 2 * u - Z2 - t - B := by exact_mod_cast (by omega : 0 ≤ 2 * u - Z2 - t - B)
  have a4 : (0 : ℚ) ≤ 2 * u - Z2 - t + B - 2 := by
    exact_mod_cast (by omega : 0 ≤ 2 * u - Z2 - t + B - 2)
  rw [Pot.raw_eq]
  linarith [mul_nonneg a1 a2, mul_nonneg a3 a4]

/-- The start against the options `(m,0,Z)`: `r = u - X ≥ a` and `r ≥ u/2` in (Q0). -/
theorem up_start_opt0 (β : ℚ) (x : Sym) (s N p q h : ℤ) (hs : (x = .L ∧ s = (1 + p - q) % 3) ∨ (x = .R ∧ s = (-1 + p - q) % 3))
    (hN : 1 + p + q + h = N) (hh : 0 ≤ h)
    (ζ2 m Z2 : ℤ) (hζ : ζ2 ≤ 2 * h) (ho : Pot.IsOption (tau x s) q ζ2 m 0 Z2) :
    U x s N p q h ≤ Pot.val β N (tau x s) q h m 0 Z2
      + g0 N (tau x s) (2 * q - 2 * h - 6 * m - tau x s) := by
  have h1 := up_start_id x s N p q h hs hN m
  have hτ : 0 ≤ tau x s := by unfold tau; split <;> (try split_ifs) <;> omega
  generalize tau x s = τ at *
  obtain ⟨a1, -, a3, a4, a5⟩ := ho
  rw [Pot.val_zero]
  unfold g0
  have h2 : (if 1 ≤ 2 * q - 2 * h - 6 * m - τ then
      max 0 (3 * (((2 * q - 2 * h - 6 * m - τ : ℤ) : ℚ) / 2) *
        (((2 * q - 2 * h - 6 * m - τ : ℤ) : ℚ) / 2 - 1) + Pot.par τ) else 0)
      ≤ Pot.E τ (q - 2 * m) (h + m) Z2 := by
    split_ifs with hA
    · exact E_ge _ _ _ _ _ hA (by omega) (by omega) (by omega) (by omega)
    · exact Pot.E_nonneg _ _ _ _
  nlinarith [sq_nonneg (h : ℚ)]

/-- The start against the options `(m,1,Z)`: `r = u - X ≥ a - 3/2` and `r ≥ u/2` in (Q0), and `c'` depends
only on `N`, `τ`, `a`. -/
theorem up_start_opt1 (β : ℚ) (x : Sym) (s N p q h : ℤ) (hs : (x = .L ∧ s = (1 + p - q) % 3) ∨ (x = .R ∧ s = (-1 + p - q) % 3))
    (hN : 1 + p + q + h = N) (hh : 0 ≤ h)
    (ζ2 m Z2 : ℤ) (hζ : ζ2 ≤ 2 * h) (ho : Pot.IsOption (tau x s) q ζ2 m 1 Z2) :
    U x s N p q h ≤ Pot.val β N (tau x s) q h m 1 Z2
      + g1 β N (tau x s) (2 * q - 2 * h - 6 * m - tau x s) := by
  have h1 := up_start_id x s N p q h hs hN m
  have hτ : 0 ≤ tau x s := by unfold tau; split <;> (try split_ifs) <;> omega
  generalize tau x s = τ at *
  obtain ⟨a1, -, a3, a4, a5⟩ := ho
  rw [Pot.val_one]
  unfold g1
  have h2 : (if 4 ≤ 2 * q - 2 * h - 6 * m - τ then
      max 0 (3 * (((2 * q - 2 * h - 6 * m - τ : ℤ) : ℚ) / 2 - 3 / 2) *
        (((2 * q - 2 * h - 6 * m - τ : ℤ) : ℚ) / 2 - 5 / 2) + Pot.par (τ + 1)) else 0)
      ≤ Pot.E (τ + 1) (q - 2 * m - 1) (h + m) Z2 := by
    split_ifs with hA
    · refine le_trans (le_of_eq ?_) (E_ge _ _ _ _ (2 * q - 2 * h - 6 * m - τ - 3) (by omega)
        (by omega) (by omega) (by omega) (by omega))
      congr 2; push_cast; ring
    · exact Pot.E_nonneg _ _ _ _
  have h3 : max (((N : ℚ) - 3 * (((2 * q - 2 * h - 6 * m - τ : ℤ) : ℚ) / 2) + 5 + 3 * (τ : ℚ) / 2) / 2
      + Pot.kap τ) (β * ((N : ℚ) - ((2 * q - 2 * h - 6 * m - τ : ℤ) : ℚ)) + Pot.lam β τ)
      = Pot.c' β N τ (q - 2 * m) (h + m) := by
    unfold Pot.c' Pot.c
    congr 1 <;> push_cast <;> ring
  rw [h3]
  nlinarith [sq_nonneg (h : ℚ)]

end DijkstraThree.Up
