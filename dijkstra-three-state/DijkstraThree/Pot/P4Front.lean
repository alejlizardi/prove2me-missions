import DijkstraThree.Pot.QLemmas

/-!
# Proposition 4: the events C, A, D (then L) at the front
-/

namespace DijkstraThree.Pot

theorem p4_frontC (β : ℚ) (N τ q h i z ζ2' : ℤ) (cost r : ℚ)
    (hβ : 3 / 5 ≤ β) (hτ : 1 ≤ τ) (hτ' : τ ≤ 3) (hi : 1 ≤ i) (hz : 0 ≤ z)
    (hq : 1 ≤ q) (hζ : ζ2' ≤ min (2 * z) (i - τ))
    (hc : 3 * (z : ℚ) + (if τ = 3 then 3 else 0) ≤ cost)
    (H : FLe β N (τ - 1) (q - 1) (h + 1) ζ2' r) : FLe β N τ q h (min (2 * z) (i - τ)) (cost + r) := by
  have hzq : (0 : ℚ) ≤ z := by exact_mod_cast hz
  have hc0 : 0 ≤ cost := by
    have : (0 : ℚ) ≤ if τ = 3 then 3 else 0 := by split_ifs <;> norm_num
    linarith
  rcases H with H | ⟨m, e, Z2, ⟨h1, h2, h3, h4, h5⟩, H⟩
  · have : CAP N τ q h ≤ CAP N (τ - 1) (q - 1) (h + 1) :=
      CAP_mono (by unfold w; push_cast; linarith)
    exact Or.inl (by linarith)
  have hmq : (0 : ℚ) ≤ m := by exact_mod_cast h1
  have hE' := E_nonneg (τ - 1 + e) (q - 1 - 2 * m - e) (h + 1 + m) Z2
  have hC : C N (τ - 1) (q - 1) (h + 1) m = C N τ q h m + 3 * m := by
    rw [C_eq, C_eq]; push_cast; ring
  -- the terms `c'`
  have hc' : c' β N τ (q - 2 * m) (h + m) + (if τ = 2 then 3 else 0) ≤
      c' β N (τ - 1) (q - 1 - 2 * m) (h + 1 + m) := by
    have a1 := c'_ge1 β N (τ - 1) (q - 1 - 2 * m) (h + 1 + m)
    have a2 := c'_ge2 β N (τ - 1) (q - 1 - 2 * m) (h + 1 + m)
    push_cast at a1 a2
    rw [← le_sub_iff_add_le]
    interval_cases τ <;> norm_num [kap, lam] at a1 a2 ⊢ <;> apply c'_le <;>
      norm_num [kap, lam] <;> linarith
  by_cases hu : q - 2 * m - e ≤ 1
  · -- `u = 1`
    refine Or.inr ⟨m, e, 1 - (τ + e), ⟨h1, h2, by omega, by omega, by omega⟩, ?_⟩
    have hE : E (τ + e) (q - 2 * m - e) (h + m) (1 - (τ + e)) = 0 := by
      rw [show q - 2 * m - e = 1 by omega]; exact E_unit _ _
    have h3 : (0 : ℚ) ≤ if τ = 2 then 3 else 0 := by split_ifs <;> norm_num
    unfold val at H ⊢
    rw [hE]
    rcases h2 with rfl | rfl <;> push_cast at H ⊢ <;> linarith
  · refine Or.inr ⟨m, e, Z2, ⟨h1, h2, by omega, by omega, by omega⟩, ?_⟩
    have hE := E_frontC (τ + e) (q - 2 * m - e) (h + m) Z2 (by omega) (by omega) (by omega)
    rw [E_congr (show τ + e - 1 = τ - 1 + e by ring)
      (show q - 2 * m - e - 1 = q - 1 - 2 * m - e by ring)
      (show h + m + 1 = h + 1 + m by ring) rfl] at hE
    have hZ : (Z2 : ℚ) ≤ 2 * z + 2 * m := by exact_mod_cast (by omega : Z2 ≤ 2 * z + 2 * m)
    have hx : (if 3 ≤ τ + e then (3 : ℚ) else 0) ≤
        (if τ = 3 then 3 else 0) + (e : ℚ) * (if τ = 2 then 3 else 0) := by
      rcases h2 with rfl | rfl <;> interval_cases τ <;> norm_num
    have hy : (0 : ℚ) ≤ (e : ℚ) * (if τ = 2 then 3 else 0) := by
      rcases h2 with rfl | rfl <;> split_ifs <;> norm_num
    have hE2 := le_trans hE (max_le
      (show (0 : ℚ) ≤ E (τ - 1 + e) (q - 1 - 2 * m - e) (h + 1 + m) Z2 + 3 * m + cost
        + (e : ℚ) * (if τ = 2 then 3 else 0) by linarith) (by linarith))
    unfold val at H ⊢
    rcases h2 with rfl | rfl <;> push_cast at H hE2 ⊢ <;> linarith

theorem p4_frontA (β : ℚ) (N τ q h ζ2 ζ2' : ℤ) (cost r : ℚ)
    (hβ : 3 / 5 ≤ β) (hτ : 0 ≤ τ) (hτ' : τ ≤ 2) (hh : 0 ≤ h)
    (hN : h + 2 ≤ N - q) (hζ : ζ2' ≤ ζ2)
    (hc : (N : ℚ) + 3 * h - q + (if τ = 0 then 2 else 5) ≤ cost)
    (H : FLe β N (τ + 1) q (h + 1) ζ2' r) : FLe β N τ q h ζ2 (cost + r) := by
  have hhq : (0 : ℚ) ≤ h := by exact_mod_cast hh
  have hNq : (h : ℚ) + 2 ≤ N - q := by exact_mod_cast hN
  have hcost : 3 * (h : ℚ) + (if τ = 0 then 4 else 7) ≤ cost := by
    split_ifs at hc ⊢ <;> linarith
  rcases H with H | ⟨m, e, Z2, ⟨h1, h2, h3, h4, h5⟩, H⟩
  · have : CAP N τ q h ≤ CAP N (τ + 1) q (h + 1) := CAP_mono (by unfold w; push_cast; linarith)
    refine Or.inl ?_
    split_ifs at hcost <;> linarith
  have hmq : (0 : ℚ) ≤ m := by exact_mod_cast h1
  have hC : C N (τ + 1) q (h + 1) m = C N τ q h m + 6 * m := by
    rw [C_eq, C_eq]; push_cast; ring
  have hc' : c' β N τ (q - 2 * m) (h + m) ≤ c' β N (τ + 1) (q - 2 * m) (h + 1 + m) := by
    have a1 := c'_ge1 β N (τ + 1) (q - 2 * m) (h + 1 + m)
    have a2 := c'_ge2 β N (τ + 1) (q - 2 * m) (h + 1 + m)
    push_cast at a1 a2
    rcases parity β τ with ⟨_, _, _, k1, k2, k3, k4⟩ | ⟨_, _, _, k1, k2, k3, k4⟩ <;>
      rw [k2] at a1 <;> rw [k4] at a2 <;> apply c'_le <;> (first | rw [k1] | rw [k3]) <;>
      push_cast <;> linarith
  refine Or.inr ⟨m, e, Z2, ⟨h1, h2, h3, by omega, by omega⟩, ?_⟩
  have hE := E_frontA (τ + e) (q - 2 * m - e) (h + m) Z2 (by omega) (by omega)
  rw [E_congr (show τ + e + 1 = τ + 1 + e by ring) rfl
    (show h + m + 1 = h + 1 + m by ring) rfl] at hE
  unfold val at H ⊢
  rcases h2 with rfl | rfl <;> interval_cases τ <;> norm_num at H hE hcost hc' hC ⊢ <;> linarith

theorem p4_frontDL (β : ℚ) (N τ q h ζ2 ζ2' : ℤ) (cost r : ℚ)
    (hβ : 3 / 5 ≤ β) (hq : 0 ≤ q) (hh : 0 ≤ h)
    (hζ : ζ2' ≤ ζ2 + 1) (hc : 3 * (h : ℚ) + q + 3 ≤ cost)
    (H : FLe β N (τ - 1) q (h + 2) ζ2' r) : FLe β N τ q h ζ2 (cost + r) := by
  have hhq : (0 : ℚ) ≤ h := by exact_mod_cast hh
  have hqq : (0 : ℚ) ≤ q := by exact_mod_cast hq
  rcases H with H | ⟨m, e, Z2, ⟨h1, h2, h3, h4, h5⟩, H⟩
  · have : CAP N τ q h ≤ CAP N (τ - 1) q (h + 2) := CAP_mono (by unfold w; push_cast; linarith)
    exact Or.inl (by linarith)
  have hmq : (0 : ℚ) ≤ m := by exact_mod_cast h1
  have hC : C N (τ - 1) q (h + 2) m = C N τ q h m + 3 * m := by
    rw [C_eq, C_eq]; push_cast; ring
  have hc' : c' β N τ (q - 2 * m) (h + m) ≤ c' β N (τ - 1) (q - 2 * m) (h + 2 + m) := by
    have a1 := c'_ge1 β N (τ - 1) (q - 2 * m) (h + 2 + m)
    have a2 := c'_ge2 β N (τ - 1) (q - 2 * m) (h + 2 + m)
    push_cast at a1 a2
    have hp := parity β (τ - 1)
    rw [sub_add_cancel] at hp
    rcases hp with ⟨_, _, _, k1, k2, k3, k4⟩ | ⟨_, _, _, k1, k2, k3, k4⟩ <;>
      rw [k1] at a1 <;> rw [k3] at a2 <;> apply c'_le <;> (first | rw [k2] | rw [k4]) <;>
      push_cast <;> linarith
  refine Or.inr ⟨m, e, Z2 - 1, ⟨h1, h2, h3, by omega, by omega⟩, ?_⟩
  have hE := E_frontD (τ + e) (q - 2 * m - e) (h + m) Z2 (by omega)
  rw [E_congr (show τ + e - 1 = τ - 1 + e by ring) rfl
    (show h + m + 2 = h + 2 + m by ring) rfl] at hE
  unfold val at H ⊢
  rcases h2 with rfl | rfl <;> push_cast at H ⊢ <;> linarith

end DijkstraThree.Pot
