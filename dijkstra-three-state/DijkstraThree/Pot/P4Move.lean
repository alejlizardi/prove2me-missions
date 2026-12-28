import DijkstraThree.Pot.QLemmas

/-!
# Proposition 4: moves, E, C inside, A inside
-/

namespace DijkstraThree.Pot

theorem p4_move (β : ℚ) (N τ q h ζ2 ζ2' : ℤ) (cost r : ℚ)
    (hζ : ζ2' ≤ ζ2) (hc : 0 ≤ cost)
    (H : FLe β N τ q h ζ2' r) : FLe β N τ q h ζ2 (cost + r) := by
  rcases H with H | ⟨m, e, Z2, ⟨h1, h2, h3, h4, h5⟩, H⟩
  · exact Or.inl (by linarith)
  · exact Or.inr ⟨m, e, Z2, ⟨h1, h2, h3, by omega, h5⟩, by linarith⟩

theorem p4_E (β : ℚ) (N τ q h ζ2 ζ2' : ℤ) (cost r : ℚ)
    (hζ : ζ2' ≤ ζ2 - 2) (hc : 0 ≤ cost)
    (H : FLe β N (τ + 2) q (h - 1) ζ2' r) : FLe β N τ q h ζ2 (cost + r) := by
  rcases H with H | ⟨m, e, Z2, ⟨h1, h2, h3, h4, h5⟩, H⟩
  · have : CAP N τ q h ≤ CAP N (τ + 2) q (h - 1) := CAP_mono (by unfold w; push_cast; linarith)
    exact Or.inl (by linarith)
  · refine Or.inr ⟨m, e, Z2 + 2, ⟨h1, h2, h3, by omega, by omega⟩, ?_⟩
    have hm : (0 : ℚ) ≤ m := by exact_mod_cast h1
    have hC : C N τ q h m ≤ C N (τ + 2) q (h - 1) m := by
      rw [C_eq, C_eq]; push_cast; nlinarith
    have hE : E (τ + e) (q - 2 * m - e) (h + m) (Z2 + 2) =
        E (τ + 2 + e) (q - 2 * m - e) (h - 1 + m) Z2 := by
      rw [← E_shift]; exact E_congr (by ring) rfl (by ring) (by ring)
    have hc' : c' β N τ (q - 2 * m) (h + m) ≤ c' β N (τ + 2) (q - 2 * m) (h - 1 + m) := by
      have a1 := c'_ge1 β N (τ + 2) (q - 2 * m) (h - 1 + m)
      have a2 := c'_ge2 β N (τ + 2) (q - 2 * m) (h - 1 + m)
      have k1 : kap (τ + 2) = kap τ := by unfold kap; rw [show (τ + 2) % 2 = τ % 2 by omega]
      have k2 : lam β (τ + 2) = lam β τ := by unfold lam; rw [show (τ + 2) % 2 = τ % 2 by omega]
      rw [k1] at a1
      rw [k2] at a2
      push_cast at a1 a2
      apply c'_le <;> push_cast <;> linarith
    unfold val at H ⊢
    rw [hE]
    rcases h2 with rfl | rfl <;> push_cast at H ⊢ <;> linarith

theorem p4_C (β : ℚ) (N τ q h ζ2 ζ2' : ℤ) (cost r : ℚ)
    (hτ : 0 ≤ τ) (hζ : ζ2' ≤ ζ2 + 2) (hc : c N τ q h ≤ cost)
    (H : FLe β N τ (q - 2) (h + 1) ζ2' r) : FLe β N τ q h ζ2 (cost + r) := by
  rcases H with H | ⟨m, e, Z2, ⟨h1, h2, h3, h4, h5⟩, H⟩
  · have hτ' : (0 : ℚ) ≤ τ := by exact_mod_cast hτ
    have : CAP N τ q h ≤ cost + CAP N τ (q - 2) (h + 1) := by
      apply CAP_three
      · unfold w; push_cast; ring
      · unfold c at hc; unfold w; linarith
    exact Or.inl (by linarith)
  · refine Or.inr ⟨m + 1, e, Z2, ⟨by omega, h2, by omega, by omega, by omega⟩, ?_⟩
    have hC : C N τ q h (m + 1) = C N τ (q - 2) (h + 1) m + c N τ q h := by
      rw [C_eq, C_eq]; unfold c; push_cast; ring
    have hE : E (τ + e) (q - 2 * (m + 1) - e) (h + (m + 1)) Z2 =
        E (τ + e) (q - 2 - 2 * m - e) (h + 1 + m) Z2 :=
      E_congr rfl (by ring) (by ring) rfl
    have hc' : c' β N τ (q - 2 * (m + 1)) (h + (m + 1)) = c' β N τ (q - 2 - 2 * m) (h + 1 + m) :=
      c'_congr _ _ _ (by ring)
    unfold val at H ⊢
    rw [hE, hC, hc']
    linarith

/-- A inside, the options after with no letter left over (`q + 1 - 2m - e ≤ 1`). -/
theorem A_small (β : ℚ) (N τ q h ζ2 m e Z2 : ℤ)
    (hβ : 3 / 5 ≤ β) (hβ' : β ≤ 7 / 10) (hτ : 0 ≤ τ)
    (hq : 0 ≤ q) (hh : 0 ≤ h) (hN : q + h ≤ N - 1) (hm : 0 ≤ m) (he : e = 0 ∨ e = 1)
    (hu : 0 ≤ q + 1 - 2 * m - e) (hu' : q + 1 - 2 * m - e ≤ 1) :
    ∃ m' e' Z2' : ℤ, IsOption τ q ζ2 m' e' Z2' ∧
      val β N τ q h m' e' Z2' ≤ val β N τ (q + 1) (h + 1) m e Z2 := by
  have hCC : ∀ m, C N τ q h m = C N τ (q + 1) (h + 1) m := by
    intro m; rw [C_eq, C_eq]; push_cast; ring
  have hE' := E_nonneg (τ + e) (q + 1 - 2 * m - e) (h + 1 + m) Z2
  have hτq : (0 : ℚ) ≤ τ := by exact_mod_cast hτ
  have hhq : (0 : ℚ) ≤ h := by exact_mod_cast hh
  have hmq : (0 : ℚ) ≤ m := by exact_mod_cast hm
  rcases eq_or_lt_of_le hu with h0 | h0
  · rcases he with rfl | rfl
    · -- `e = 0`, `q + 1 = 2m`
      obtain rfl : q = 2 * m - 1 := by omega
      refine ⟨m - 1, 1, min (ζ2 + 2 * (m - 1)) (2 * m - 1 - 2 * (m - 1) - τ - 2 * 1),
        ⟨by omega, Or.inr rfl, by omega, by omega, by omega⟩, ?_⟩
      rw [val_one, val_zero, E_zero (by omega)]
      simp only [add_zero, sub_zero] at hE'
      have hm1 : (1 : ℚ) ≤ m := by exact_mod_cast (by omega : (1 : ℤ) ≤ m)
      have hNq : 2 * (m : ℚ) + h ≤ N := by exact_mod_cast (by omega : 2 * m + h ≤ N)
      have key : c' β N τ (2 * m - 1 - 2 * (m - 1)) (h + (m - 1)) ≤
          (N : ℚ) + 3 * (h + m) - 1 + 3 * τ := by
        have hS : (0 : ℚ) ≤ N + 2 * (h + m) - 4 + τ := by linarith
        have hS' := mul_le_mul_of_nonneg_right hβ' hS
        rcases parity β τ with ⟨hp, _, _, k1, _, k2, _⟩ | ⟨_, _, _, k1, _, k2, _⟩
        · have : (1 : ℚ) ≤ τ := by exact_mod_cast (by omega : (1 : ℤ) ≤ τ)
          apply c'_le
          · rw [k1]; push_cast; linarith
          · rw [k2]; push_cast; linarith
        · apply c'_le
          · rw [k1]; push_cast; linarith
          · rw [k2]; push_cast; linarith
      have hC : C N τ (2 * m - 1 + 1) (h + 1) m = C N τ (2 * m - 1) h (m - 1) +
          ((N : ℚ) + 3 * (h + m) - 1 + 3 * τ) := by
        rw [C_eq, C_eq]; push_cast; ring
      linarith
    · -- `e = 1`, `q = 2m`
      refine ⟨m, 0, min (ζ2 + 2 * m) (q - 2 * m - τ - 2 * 0),
        ⟨by omega, Or.inl rfl, by omega, by omega, by omega⟩, ?_⟩
      rw [val_zero, val_one, E_zero (by omega), hCC]
      have h1 := c'_ge2 β N τ (q + 1 - 2 * m) (h + 1 + m)
      have h2 : ((h + 1 + m : ℤ) : ℚ) - ((q + 1 - 2 * m : ℤ) : ℚ) = h + m := by
        rw [show q + 1 - 2 * m = 1 by omega]; push_cast; ring
      rw [h2] at h1
      have h3 : (0 : ℚ) ≤ N := by exact_mod_cast (by omega : (0 : ℤ) ≤ N)
      have h4 : 0 ≤ β * ((N : ℚ) + 2 * (h + m) + τ) := mul_nonneg (by linarith) (by linarith)
      have h5 : 0 ≤ lam β τ := by unfold lam; split_ifs <;> linarith
      linarith
  · -- `u = 0`
    refine ⟨m, e, min (ζ2 + 2 * m) (q - 2 * m - τ - 2 * e),
      ⟨by omega, he, by omega, by omega, by omega⟩, ?_⟩
    unfold val
    rw [E_zero (u := q - 2 * m - e) (by omega), hCC,
      c'_congr β N τ (show (h + m) - (q - 2 * m) = (h + 1 + m) - (q + 1 - 2 * m) by ring)]
    linarith

/-- A inside, both cases. -/
theorem A_inside (β : ℚ) (N τ q h ζ2 ζ2' : ℤ) (cost r : ℚ)
    (hβ : 3 / 5 ≤ β) (hβ' : β ≤ 7 / 10) (hτ : 0 ≤ τ)
    (hq : 0 ≤ q) (hh : 0 ≤ h) (hN : q + h ≤ N - 1) (hc : 0 ≤ cost)
    (hζ : ζ2' ≤ ζ2 + 1 ∨ (ζ2' = ζ2 + 2 ∧ 3 * ((h : ℚ) - (ζ2 : ℚ) / 2) ≤ cost))
    (H : FLe β N τ (q + 1) (h + 1) ζ2' r) : FLe β N τ q h ζ2 (cost + r) := by
  rcases H with H | ⟨m, e, Z2, ⟨h1, h2, h3, h4, h5⟩, H⟩
  · have : CAP N τ q h ≤ CAP N τ (q + 1) (h + 1) := CAP_mono (by unfold w; push_cast; linarith)
    exact Or.inl (by linarith)
  · by_cases hu : q + 1 - 2 * m - e ≤ 1
    · obtain ⟨m', e', Z', hO, hV⟩ :=
        A_small β N τ q h ζ2 m e Z2 hβ hβ' hτ hq hh hN h1 h2 h3 hu
      exact Or.inr ⟨m', e', Z', hO, by linarith⟩
    have hC : C N τ q h m = C N τ (q + 1) (h + 1) m := by
      rw [C_eq, C_eq]; push_cast; ring
    have hc' := c'_congr β N τ (show (h + m) - (q - 2 * m) = (h + 1 + m) - (q + 1 - 2 * m) by ring)
    have hE0 : ∀ Z, E (τ + e) (q - 2 * m - e + 1) (h + m + 1) Z =
        E (τ + e) (q + 1 - 2 * m - e) (h + 1 + m) Z := fun Z =>
      E_congr rfl (by ring) (by ring) rfl
    by_cases hZ : Z2 - 1 ≤ ζ2 + 2 * m
    · refine Or.inr ⟨m, e, Z2 - 1, ⟨h1, h2, by omega, hZ, by omega⟩, ?_⟩
      have hE := E_half (τ + e) (q - 2 * m - e) (h + m) Z2 (by omega)
      rw [hE0] at hE
      unfold val at H ⊢
      rw [hC, hc']
      linarith
    · rcases hζ with hζ | ⟨hζ, hcost⟩
      · omega
      obtain rfl : Z2 = ζ2 + 2 * m + 2 := by omega
      refine Or.inr ⟨m, e, ζ2 + 2 * m, ⟨h1, h2, by omega, le_rfl, by omega⟩, ?_⟩
      have hE := E_one_max (τ + e) (q - 2 * m - e) (h + m) (ζ2 + 2 * m)
      rw [hE0] at hE
      have hmax : max 0 (3 * (((h + m : ℤ) : ℚ) - ((ζ2 + 2 * m : ℤ) : ℚ) / 2)) ≤ cost :=
        max_le hc (by push_cast; linarith)
      unfold val at H ⊢
      rw [hC, hc']
      linarith

theorem p4_A_half (β : ℚ) (N τ q h ζ2 ζ2' : ℤ) (cost r : ℚ)
    (hβ : 3 / 5 ≤ β) (hβ' : β ≤ 7 / 10) (hτ : 0 ≤ τ) (hτ' : τ ≤ 3)
    (hq : 0 ≤ q) (hh : 0 ≤ h) (hN : q + h ≤ N - 1) (hζ : ζ2' ≤ ζ2 + 1) (hc : 0 ≤ cost)
    (H : FLe β N τ (q + 1) (h + 1) ζ2' r) : FLe β N τ q h ζ2 (cost + r) :=
  A_inside β N τ q h ζ2 ζ2' cost r hβ hβ' hτ hq hh hN hc (Or.inl hζ) H

theorem p4_A_full (β : ℚ) (N τ q h z : ℤ) (cost r : ℚ)
    (hβ : 3 / 5 ≤ β) (hβ' : β ≤ 7 / 10) (hτ : 0 ≤ τ) (hτ' : τ ≤ 3)
    (hq : 0 ≤ q) (hh : 0 ≤ h) (hN : q + h ≤ N - 1) (hz : z ≤ h) (hc : 3 * ((h : ℚ) - z) ≤ cost)
    (H : FLe β N τ (q + 1) (h + 1) (2 * z + 2) r) : FLe β N τ q h (2 * z) (cost + r) := by
  have hz' : (z : ℚ) ≤ h := by exact_mod_cast hz
  exact A_inside β N τ q h (2 * z) (2 * z + 2) cost r hβ hβ' hτ hq hh hN (by linarith)
    (Or.inr ⟨rfl, by push_cast; linarith⟩) H

end DijkstraThree.Pot
