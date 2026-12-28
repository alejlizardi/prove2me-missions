import DijkstraThree.Pot.QLemmas

/-!
# Proposition 4: D inside, and D at the front then R
-/

namespace DijkstraThree.Pot

theorem p4_D (β : ℚ) (N τ q h ζ2 ζ2' : ℤ) (cost r : ℚ)
    (hβ : 3 / 5 ≤ β) (hβ' : β ≤ 7 / 10) (hτ : 0 ≤ τ) (hτ' : τ ≤ 3)
    (hq : 1 ≤ q) (hh : 0 ≤ h) (hN : q + h ≤ N - 1) (hζ : ζ2' ≤ ζ2 ∨ (-2 ≤ ζ2 ∧ ζ2' ≤ ζ2 + 4))
    (hc : c N τ q h + 3 * h + 3 ≤ cost)
    (H : FLe β N τ (q - 1) (h + 2) ζ2' r) : FLe β N τ q h ζ2 (cost + r) := by
  have hτq : (0 : ℚ) ≤ τ := by exact_mod_cast hτ
  have hhq : (0 : ℚ) ≤ h := by exact_mod_cast hh
  have hcdef : c N τ q h = (N : ℚ) + 3 * h - 3 * q + 5 + 3 * τ := rfl
  rcases H with H | ⟨m, e, Z2, ⟨h1, h2, h3, h4, h5⟩, H⟩
  · have : CAP N τ q h ≤ cost + CAP N τ (q - 1) (h + 2) := by
      apply CAP_three
      · unfold w; push_cast; ring
      · unfold w; linarith
    exact Or.inl (by linarith)
  have hmq : (0 : ℚ) ≤ m := by exact_mod_cast h1
  have hE' := E_nonneg (τ + e) (q - 1 - 2 * m - e) (h + 2 + m) Z2
  have hNq : (q : ℚ) + h + 1 ≤ N := by exact_mod_cast (by omega : q + h + 1 ≤ N)
  have hC1 : C N τ q h (m + 1) = c N τ q h + C N τ (q - 1) (h + 2) m := by
    rw [C_eq, C_eq, hcdef]; push_cast; ring
  have hC0 : C N τ (q - 1) (h + 2) m = C N τ q h m + 9 * m := by
    rw [C_eq, C_eq]; push_cast; ring
  rcases eq_or_lt_of_le h3 with h0 | h0
  · -- `u' = 0`
    rcases h2 with rfl | rfl
    · obtain rfl : q = 2 * m + 1 := by omega
      refine Or.inr ⟨m, 1, min (ζ2 + 2 * m) (2 * m + 1 - 2 * m - τ - 2 * 1),
        ⟨h1, Or.inr rfl, by omega, by omega, by omega⟩, ?_⟩
      rw [val_one, E_zero (by omega)]
      rw [val_zero] at H
      simp only [add_zero, sub_zero] at hE'
      push_cast at hNq hcdef
      have key : c' β N τ (2 * m + 1 - 2 * m) (h + m) ≤
          (N : ℚ) + 6 * h + 3 * m + 5 + 3 * τ := by
        have hS : (0 : ℚ) ≤ N + 2 * (h + m - 1) + τ + 2 := by linarith
        have hS' := mul_le_mul_of_nonneg_right hβ' hS
        rcases parity β τ with ⟨_, _, _, k1, _, k2, _⟩ | ⟨_, _, _, k1, _, k2, _⟩ <;>
          apply c'_le <;> (first | rw [k1] | rw [k2]) <;> push_cast <;> linarith
      linarith
    · obtain rfl : q = 2 * m + 2 := by omega
      refine Or.inr ⟨m + 1, 0, min (ζ2 + 2 * (m + 1)) (2 * m + 2 - 2 * (m + 1) - τ - 2 * 0),
        ⟨by omega, Or.inl rfl, by omega, by omega, by omega⟩, ?_⟩
      rw [val_zero, E_zero (by omega), hC1]
      rw [val_one] at H
      have h6 := c'_ge2 β N τ (2 * m + 2 - 1 - 2 * m) (h + 2 + m)
      push_cast at hNq h6
      have h7 : 0 ≤ β * ((N : ℚ) + 2 * (h + 2 + m - (2 * m + 2 - 1 - 2 * m)) + τ) :=
        mul_nonneg (by linarith) (by linarith)
      have h8 : 0 ≤ lam β τ := by unfold lam; split_ifs <;> linarith
      linarith
  have hc' := c'_congr β N τ
    (show (h + (m + 1)) - (q - 2 * (m + 1)) = (h + 2 + m) - (q - 1 - 2 * m) by ring)
  have hE0 : ∀ Z, E (τ + e) (q - 2 * (m + 1) - e + 1) (h + (m + 1) + 1) Z =
      E (τ + e) (q - 1 - 2 * m - e) (h + 2 + m) Z := fun Z =>
    E_congr rfl (by ring) (by ring) rfl
  by_cases hZ : Z2 - 1 ≤ ζ2 + 2 * (m + 1)
  · refine Or.inr ⟨m + 1, e, Z2 - 1, ⟨by omega, h2, by omega, hZ, by omega⟩, ?_⟩
    have hE := E_half (τ + e) (q - 2 * (m + 1) - e) (h + (m + 1)) Z2 (by omega)
    rw [hE0] at hE
    unfold val at H ⊢
    rw [hC1, hc']
    linarith
  · rcases hζ with hζ | ⟨hζ0, hζ⟩
    · omega
    obtain rfl : Z2 = ζ2 + 2 * (m + 1) + 2 := by omega
    refine Or.inr ⟨m + 1, e, ζ2 + 2 * (m + 1), ⟨by omega, h2, by omega, le_rfl, by omega⟩, ?_⟩
    have hE := E_one_max (τ + e) (q - 2 * (m + 1) - e) (h + (m + 1)) (ζ2 + 2 * (m + 1))
    rw [hE0] at hE
    have hζq : (-2 : ℚ) ≤ ζ2 := by exact_mod_cast hζ0
    have hmax : max 0 (3 * (((h + (m + 1) : ℤ) : ℚ) - ((ζ2 + 2 * (m + 1) : ℤ) : ℚ) / 2)) ≤
        3 * h + 3 := max_le (by linarith) (by push_cast; linarith)
    unfold val at H ⊢
    rw [hC1, hc']
    linarith

theorem p4_frontDR (β : ℚ) (N τ q h ζ2 ζ2' : ℤ) (cost r : ℚ)
    (hβ : 3 / 5 ≤ β) (hβ' : β ≤ 7 / 10) (hτ : 0 ≤ τ) (hτ' : τ ≤ 3)
    (hq : 1 ≤ q) (hh : 0 ≤ h) (hN : q + h ≤ N - 1) (hζ : ζ2' ≤ ζ2) (hc : c N τ q h + 3 * h + 3 ≤ cost)
    (H : FLe β N τ (q - 1) (h + 2) ζ2' r) : FLe β N τ q h ζ2 (cost + r) :=
  p4_D β N τ q h ζ2 ζ2' cost r hβ hβ' hτ hτ' hq hh hN (Or.inl hζ) hc H

end DijkstraThree.Pot
