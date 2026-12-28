import DijkstraThree.Pot.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Push

/-!
# Small tools for the potential: unfolding `E`, `c'`, `val`, `CAP`
-/

namespace DijkstraThree.Pot

/-- All parity terms at `τ` and `τ + 1`. -/
theorem parity (β : ℚ) (τ : ℤ) :
    (τ % 2 = 1 ∧ par τ = 3 / 4 ∧ par (τ + 1) = 0 ∧ kap τ = -1 / 2 ∧ kap (τ + 1) = -2 ∧
      lam β τ = 2 * β ∧ lam β (τ + 1) = 0) ∨
    (τ % 2 = 0 ∧ par τ = 0 ∧ par (τ + 1) = 3 / 4 ∧ kap τ = -2 ∧ kap (τ + 1) = -1 / 2 ∧
      lam β τ = 0 ∧ lam β (τ + 1) = 2 * β) := by
  rcases Int.emod_two_eq_zero_or_one τ with h | h
  · have h1 : (τ + 1) % 2 = 1 := by omega
    right; simp [par, kap, lam, h, h1]
  · have h1 : (τ + 1) % 2 = 0 := by omega
    left; simp [par, kap, lam, h, h1]

theorem raw_eq (τ u h Z2 : ℤ) : raw τ u h Z2 =
    3 * ((u : ℚ) ^ 2 - u + u * ((2 * h + τ) / 2) - 2 * (((Z2 : ℚ) + τ) / 2) * ((2 * h + τ) / 2)
      - 3 * u * (((Z2 : ℚ) + τ) / 2) + 3 * (((Z2 : ℚ) + τ) / 2) ^ 2 + ((Z2 : ℚ) + τ) / 2)
      + par τ := by
  unfold raw Q; push_cast; ring

theorem E_nonneg (τ u h Z2 : ℤ) : 0 ≤ E τ u h Z2 := by
  unfold E; split_ifs
  · exact le_rfl
  · exact le_max_left _ _

theorem E_zero {τ u h Z2 : ℤ} (hu : u ≤ 0) : E τ u h Z2 = 0 := by
  unfold E; rw [if_pos hu]

theorem raw_le_E {τ u h Z2 : ℤ} (hu : 1 ≤ u) : raw τ u h Z2 ≤ E τ u h Z2 := by
  unfold E; rw [if_neg (by omega)]; exact le_max_right _ _

theorem E_le {τ u h Z2 : ℤ} {b : ℚ} (hb : 0 ≤ b) (H : 1 ≤ u → raw τ u h Z2 ≤ b) :
    E τ u h Z2 ≤ b := by
  unfold E; split_ifs with hu
  · exact hb
  · exact max_le hb (H (by omega))

theorem E_congr {τ u h Z τ' u' h' Z' : ℤ} (h1 : τ = τ') (h2 : u = u') (h3 : h = h')
    (h4 : Z = Z') : E τ u h Z = E τ' u' h' Z' := by
  subst h1 h2 h3 h4; rfl

/-- `τ + 2` with one hole less is `τ` with `Z` larger by 1. -/
theorem E_shift (τ u h Z2 : ℤ) : E (τ + 2) u (h - 1) (Z2 - 2) = E τ u h Z2 := by
  have h1 : par (τ + 2) = par τ := by unfold par; rw [show (τ + 2) % 2 = τ % 2 by omega]
  unfold E raw
  rw [h1, show 2 * (h - 1) + (τ + 2) = 2 * h + τ by ring,
    show Z2 - 2 + (τ + 2) = Z2 + τ by ring]

theorem c'_le {β : ℚ} {N τ q h : ℤ} {A : ℚ}
    (h1 : ((N : ℚ) + 3 * h - 3 * q + 5 + 3 * τ) / 2 + kap τ ≤ A)
    (h2 : β * ((N : ℚ) + 2 * ((h : ℚ) - q) + τ) + lam β τ ≤ A) : c' β N τ q h ≤ A :=
  max_le h1 h2

theorem c'_ge1 (β : ℚ) (N τ q h : ℤ) :
    ((N : ℚ) + 3 * h - 3 * q + 5 + 3 * τ) / 2 + kap τ ≤ c' β N τ q h := le_max_left _ _

theorem c'_ge2 (β : ℚ) (N τ q h : ℤ) :
    β * ((N : ℚ) + 2 * ((h : ℚ) - q) + τ) + lam β τ ≤ c' β N τ q h := le_max_right _ _

/-- `c'` depends on `q`, `h` only through `h - q`. -/
theorem c'_congr (β : ℚ) (N τ : ℤ) {q h q' h' : ℤ} (H : h - q = h' - q') :
    c' β N τ q h = c' β N τ q' h' := by
  have H' : (h : ℚ) - q = h' - q' := by exact_mod_cast H
  unfold c' c
  rw [H', show (N : ℚ) + 3 * h - 3 * q + 5 + 3 * τ = N + 3 * h' - 3 * q' + 5 + 3 * τ by linarith]

theorem C_eq (N τ q h m : ℤ) : C N τ q h m =
    (m : ℚ) * ((N : ℚ) + 3 * h - 3 * q + 5 + 3 * τ) + 9 * (m : ℚ) * ((m : ℚ) - 1) / 2 := rfl

theorem val_zero (β : ℚ) (N τ q h m Z2 : ℤ) :
    val β N τ q h m 0 Z2 = C N τ q h m + E τ (q - 2 * m) (h + m) Z2 := by
  unfold val; simp

theorem val_one (β : ℚ) (N τ q h m Z2 : ℤ) :
    val β N τ q h m 1 Z2 =
      C N τ q h m + c' β N τ (q - 2 * m) (h + m) + E (τ + 1) (q - 2 * m - 1) (h + m) Z2 := by
  unfold val; simp

/-- `CAP` is monotone in `w`. -/
theorem CAP_mono {N τ q h τ' q' h' : ℤ} (H : w N τ' q' h' ≤ w N τ q h) :
    CAP N τ q h ≤ CAP N τ' q' h' := by
  unfold CAP
  have h1 : max (w N τ' q' h') 0 ≤ max (w N τ q h) 0 := max_le_max_right _ H
  have h2 : 0 ≤ max (w N τ' q' h') 0 := le_max_right _ _
  nlinarith

/-- `CAP` when `w` falls by `3` and the cost is at least `5 - 3w`. -/
theorem CAP_three {N τ q h τ' q' h' : ℤ} {cost : ℚ} (H : w N τ' q' h' = w N τ q h - 3)
    (hc : 5 - 3 * w N τ q h ≤ cost) : CAP N τ q h ≤ cost + CAP N τ' q' h' := by
  unfold CAP
  rw [H]
  generalize w N τ q h = x at *
  rcases max_cases x 0 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases max_cases (x - 3) 0 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h1, h3] <;>
    nlinarith [sq_nonneg (x - 3)]

end DijkstraThree.Pot
