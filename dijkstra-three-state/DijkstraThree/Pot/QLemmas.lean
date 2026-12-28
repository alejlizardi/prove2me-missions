import DijkstraThree.Pot.Tools

/-!
# Section 4: the formulas (Q1)-(Q8) as statements on `E`
-/

namespace DijkstraThree.Pot

theorem E_anti (τ u h Z2 Z2' : ℤ) (hτ : 0 ≤ τ) (hh : 0 ≤ h) (hZ : Z2 ≤ Z2') (hX : Z2' + τ ≤ u) :
    E τ u h Z2' ≤ E τ u h Z2 := by
  rcases eq_or_lt_of_le hZ with rfl | hlt
  · exact le_rfl
  refine E_le (E_nonneg _ _ _ _) fun hu => le_trans ?_ (raw_le_E hu)
  have h1 : (0 : ℚ) ≤ Z2' - Z2 := by exact_mod_cast (by omega : (0 : ℤ) ≤ Z2' - Z2)
  have h2 : (0 : ℚ) ≤ 6 * u - 3 * (Z2 + Z2' + 2 * τ) + 2 * (2 * h + τ) - 2 := by
    exact_mod_cast (by omega : (0 : ℤ) ≤ 6 * u - 3 * (Z2 + Z2' + 2 * τ) + 2 * (2 * h + τ) - 2)
  have h3 := mul_nonneg h1 h2
  rw [raw_eq, raw_eq]
  nlinarith

theorem E_lower (τ u h Z2 : ℤ) (hτ : 0 ≤ τ) (hh : 0 ≤ h) (hu : 0 ≤ u) (hX : Z2 + τ ≤ u) :
    3 / 4 * (u : ℚ) ^ 2 - 3 / 2 * u ≤ E τ u h Z2 := by
  rcases eq_or_lt_of_le hu with rfl | hlt
  · rw [E_zero le_rfl]; norm_num
  have h1 := E_anti τ u h Z2 (u - τ) hτ hh (by omega) (by omega)
  have h2 : raw τ u h (u - τ) ≤ _ := raw_le_E (by omega)
  rw [raw_eq] at h2
  push_cast at h2
  rcases parity 0 τ with ⟨_, hp, _⟩ | ⟨_, hp, _⟩ <;> rw [hp] at h2 <;> nlinarith

theorem E_unit (τ h : ℤ) : E τ 1 h (1 - τ) = 0 := by
  refine le_antisymm (E_le le_rfl fun _ => ?_) (E_nonneg _ _ _ _)
  rw [raw_eq]
  push_cast
  rcases parity 0 τ with ⟨_, hp, _⟩ | ⟨_, hp, _⟩ <;> rw [hp] <;> nlinarith

theorem E_half (τ u h Z2 : ℤ) (hX : Z2 + τ ≤ u + 1) :
    E τ u h (Z2 - 1) ≤ E τ (u + 1) (h + 1) Z2 := by
  refine E_le (E_nonneg _ _ _ _) fun hu => le_trans ?_ (raw_le_E (by omega))
  have h1 : (Z2 : ℚ) + τ ≤ u + 1 := by exact_mod_cast hX
  have h2 : (1 : ℚ) ≤ u := by exact_mod_cast hu
  rw [raw_eq, raw_eq]
  push_cast
  nlinarith

/-- (Q3) without a condition on `Z`. -/
theorem E_one_max (τ u h Z2 : ℤ) :
    E τ u h Z2 ≤ E τ (u + 1) (h + 1) (Z2 + 2) + max 0 (3 * ((h : ℚ) - (Z2 : ℚ) / 2)) := by
  have h0 := le_max_left (0 : ℚ) (3 * ((h : ℚ) - (Z2 : ℚ) / 2))
  have h1 := le_max_right (0 : ℚ) (3 * ((h : ℚ) - (Z2 : ℚ) / 2))
  refine E_le (add_nonneg (E_nonneg _ _ _ _) h0) fun hu => ?_
  have h2 : raw τ (u + 1) (h + 1) (Z2 + 2) ≤ _ := raw_le_E (by omega)
  have h3 : raw τ u h Z2 =
      raw τ (u + 1) (h + 1) (Z2 + 2) + 3 * ((h : ℚ) - (Z2 : ℚ) / 2) := by
    rw [raw_eq, raw_eq]; push_cast; ring
  linarith

theorem E_one (τ u h Z2 : ℤ) (hZ : Z2 ≤ 2 * h) :
    E τ u h Z2 ≤ E τ (u + 1) (h + 1) (Z2 + 2) + 3 * ((h : ℚ) - (Z2 : ℚ) / 2) := by
  have h1 := E_one_max τ u h Z2
  have h2 : (Z2 : ℚ) ≤ 2 * h := by exact_mod_cast hZ
  rwa [max_eq_right (by linarith)] at h1

theorem E_frontC (τ u h Z2 : ℤ) (hτ : 1 ≤ τ) (hτ' : τ ≤ 4) (hu : 2 ≤ u) :
    E τ u h Z2 ≤
      max 0 (E (τ - 1) (u - 1) (h + 1) Z2 + 3 * ((Z2 : ℚ) / 2) + if 3 ≤ τ then 3 else 0) := by
  refine E_le (le_max_left _ _) fun _ => le_trans ?_ (le_max_right _ _)
  have h2 : raw (τ - 1) (u - 1) (h + 1) Z2 ≤ _ := raw_le_E (by omega)
  refine le_trans ?_ (add_le_add_left (add_le_add_left h2 _) _)
  rw [raw_eq, raw_eq]
  interval_cases τ <;> norm_num [par] <;> nlinarith

theorem E_frontA (τ u h Z2 : ℤ) (hτ : 0 ≤ τ) (hh : 0 ≤ h) :
    E τ u h Z2 ≤ E (τ + 1) u (h + 1) Z2 + 3 * h + 3 / 2 * τ + if τ % 2 = 1 then 3 / 2 else 0 := by
  have h0 := E_nonneg (τ + 1) u (h + 1) Z2
  have h1 : (0 : ℚ) ≤ τ := by exact_mod_cast hτ
  have h2 : (0 : ℚ) ≤ h := by exact_mod_cast hh
  refine E_le (by split_ifs <;> linarith) fun hu => ?_
  have h3 : raw (τ + 1) u (h + 1) Z2 ≤ _ := raw_le_E hu
  rw [raw_eq] at h3 ⊢
  push_cast at h3
  rcases parity 0 τ with ⟨hm, hp, hp', _⟩ | ⟨hm, hp, hp', _⟩ <;> rw [hp'] at h3 <;> rw [hp, hm] <;>
    norm_num <;> nlinarith

theorem E_frontD (τ u h Z2 : ℤ) (hX : Z2 - 1 + τ ≤ u) :
    E τ u h (Z2 - 1) ≤ E (τ - 1) u (h + 2) Z2 + 3 / 4 := by
  have h0 := E_nonneg (τ - 1) u (h + 2) Z2
  have h1 : (Z2 : ℚ) - 1 + τ ≤ u := by exact_mod_cast hX
  refine E_le (by linarith) fun hu => ?_
  have h3 : raw (τ - 1) u (h + 2) Z2 ≤ _ := raw_le_E hu
  rw [raw_eq] at h3 ⊢
  push_cast at h3 ⊢
  have hp := parity 0 (τ - 1)
  rw [sub_add_cancel] at hp
  rcases hp with ⟨_, hp, hp', _⟩ | ⟨_, hp, hp', _⟩ <;> rw [hp] at h3 <;> rw [hp'] <;> nlinarith

theorem E_bottom (t u h Z2 : ℤ) (hu : 2 ≤ u) :
    (Z2 + t + 3 ≤ u - 1 → Z2 ≤ 2 * h →
      E t (u - 2) (h + 1) (Z2 + 2) ≤ E (t + 3) u h Z2) ∧
    (Z2 + t + 3 = u →
      E t (u - 2) (h + 1) (Z2 + 1) ≤ E (t + 3) u h Z2 + 3 / 4) := by
  have h0 := E_nonneg (t + 3) u h Z2
  have h3 : raw (t + 3) u h Z2 ≤ _ := raw_le_E (by omega)
  have hu' : (2 : ℚ) ≤ u := by exact_mod_cast hu
  have hp3 : par (t + 3) = par (t + 1) := by
    unfold par; rw [show (t + 3) % 2 = (t + 1) % 2 by omega]
  rw [raw_eq, hp3] at h3
  constructor
  · intro h1 h2
    have h1' : (Z2 : ℚ) + t + 3 ≤ u - 1 := by exact_mod_cast h1
    have h2' : (Z2 : ℚ) ≤ 2 * h := by exact_mod_cast h2
    refine E_le h0 fun _ => ?_
    rw [raw_eq]
    push_cast at h3 ⊢
    rcases parity 0 t with ⟨_, hp, hp', _⟩ | ⟨_, hp, hp', _⟩ <;> rw [hp'] at h3 <;> rw [hp] <;>
      nlinarith
  · intro h1
    obtain rfl : Z2 = u - t - 3 := by omega
    refine E_le (by linarith) fun _ => ?_
    rw [raw_eq]
    push_cast at h3 ⊢
    rcases parity 0 t with ⟨_, hp, hp', _⟩ | ⟨_, hp, hp', _⟩ <;> rw [hp'] at h3 <;> rw [hp] <;>
      nlinarith

theorem fLe_iff (β : ℚ) (N τ q h ζ2 : ℤ) (r : ℚ) (hτ : 0 ≤ τ) (hq : 0 ≤ q) (hh : 0 ≤ h) :
    FLe β N τ q h ζ2 r ↔ F β N τ q h ζ2 ≤ r := by
  unfold F
  rw [Finset.inf'_le_iff]
  constructor
  · rintro (H | ⟨m, e, Z2, ⟨h1, h2, h3, h4, h5⟩, H⟩)
    · exact ⟨0, by simp, le_trans (min_le_left _ _) H⟩
    · refine ⟨m.toNat, by rw [Finset.mem_range]; omega, le_trans ?_ H⟩
      rw [Int.toNat_of_nonneg h1]
      have key : bestVal β N τ q h ζ2 m e ≤ val β N τ q h m e Z2 := by
        unfold bestVal
        rw [if_pos h3]
        unfold val
        have := E_anti (τ + e) (q - 2 * m - e) (h + m) Z2
          (min (ζ2 + 2 * m) (q - 2 * m - τ - 2 * e)) (by omega) (by omega) (by omega) (by omega)
        linarith
      rcases h2 with rfl | rfl
      · exact le_trans (le_trans (min_le_right _ _) (min_le_left _ _)) key
      · exact le_trans (le_trans (min_le_right _ _) (min_le_right _ _)) key
  · rintro ⟨m, _, H⟩
    have key : ∀ e : ℤ, (e = 0 ∨ e = 1) → bestVal β N τ q h ζ2 m e ≤ r → FLe β N τ q h ζ2 r := by
      intro e he H
      unfold bestVal at H
      split_ifs at H with h3
      · exact Or.inr ⟨m, e, _, ⟨by omega, he, h3, by omega, by omega⟩, H⟩
      · exact Or.inl H
    rcases min_le_iff.1 H with H | H
    · exact Or.inl H
    rcases min_le_iff.1 H with H | H
    · exact key 0 (Or.inl rfl) H
    · exact key 1 (Or.inr rfl) H

end DijkstraThree.Pot
