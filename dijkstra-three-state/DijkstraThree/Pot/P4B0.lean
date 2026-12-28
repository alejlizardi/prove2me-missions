import DijkstraThree.Pot.QLemmas

/-!
# Proposition 4: B with `s = 0`
-/

namespace DijkstraThree.Pot

theorem p4_B0 (β : ℚ) (N q h ζ2 ζ2' : ℤ) (cost r : ℚ)
    (hβ : 3 / 5 ≤ β) (hβ' : β ≤ 7 / 10) (hN8 : 8 ≤ N)
    (hq : 0 ≤ q) (hh : 0 ≤ h) (hN : q + h ≤ N - 1) (hζ0 : 0 ≤ ζ2) (hζ : ζ2' ≤ ζ2) (hz : ζ2' ≤ 2 * h)
    (hc : 2 * (N : ℚ) + 3 * h - 3 * q + 1 ≤ cost)
    (H : FLe β N 3 q h ζ2' r) : FLe β N 0 q h ζ2 (cost + r) := by
  have hhq : (0 : ℚ) ≤ h := by exact_mod_cast hh
  have hqq : (0 : ℚ) ≤ q := by exact_mod_cast hq
  have hN8q : (8 : ℚ) ≤ N := by exact_mod_cast hN8
  have hNq : (q : ℚ) + h ≤ N - 1 := by exact_mod_cast hN
  rcases H with H | ⟨m, e, Z2, ⟨h1, h2, h3, h4, h5⟩, H⟩
  · have hw : w N 3 q h = w N 0 q h - 3 / 2 := by unfold w; push_cast; ring
    have hw1 : cost ≥ N + 1 - 3 * w N 0 q h := by unfold w; push_cast; linarith
    have hw2 : w N 0 q h ≤ 2 / 3 * N - 1 := by unfold w; push_cast; linarith
    refine Or.inl ?_
    unfold CAP at H ⊢
    rw [hw] at H
    generalize w N 0 q h = x at *
    rcases max_cases x 0 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases max_cases (x - 3 / 2) 0 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h1] <;> rw [h3] at H <;>
      nlinarith
  have hmq : (0 : ℚ) ≤ m := by exact_mod_cast h1
  have hE' := E_nonneg (3 + e) (q - 2 * m - e) (h + m) Z2
  have hC : C N 3 q h m = C N 0 q h m + 9 * m := by
    rw [C_eq, C_eq]; push_cast; ring
  have a1 := c'_ge1 β N 3 (q - 2 * m) (h + m)
  have a2 := c'_ge2 β N 3 (q - 2 * m) (h + m)
  norm_num [kap, lam] at a1 a2
  by_cases hu : 2 ≤ q - 2 * m - e
  · have hC1 : C N 0 q h (m + 1) = C N 3 q h m + (N + 3 * h - 3 * q + 5) := by
      rw [C_eq, C_eq]; push_cast; ring
    have hc' : c' β N 0 (q - 2 * (m + 1)) (h + (m + 1)) ≤ c' β N 3 (q - 2 * m) (h + m) + 7 / 10 := by
      apply c'_le <;> norm_num [kap, lam] <;> linarith
    have hE : ∃ Z, Z ≤ ζ2 + 2 * (m + 1) ∧ Z ≤ q - 2 * (m + 1) - 0 - 2 * e ∧
        E (0 + e) (q - 2 * (m + 1) - e) (h + (m + 1)) Z ≤
          E (3 + e) (q - 2 * m - e) (h + m) Z2 + 3 / 4 := by
      obtain ⟨b1, b2⟩ := E_bottom e (q - 2 * m - e) (h + m) Z2 hu
      have hE0 : ∀ Z, E e (q - 2 * m - e - 2) (h + m + 1) Z =
          E (0 + e) (q - 2 * (m + 1) - e) (h + (m + 1)) Z := fun Z =>
        E_congr (by ring) (by ring) (by ring) rfl
      rw [hE0, add_comm e 3] at b1 b2
      by_cases hX : Z2 + e + 3 = q - 2 * m - e
      · exact ⟨Z2 + 1, by omega, by omega, b2 hX⟩
      · have := b1 (by omega) (by omega)
        exact ⟨Z2 + 2, by omega, by omega, by linarith⟩
    obtain ⟨Z, z1, z2, hE⟩ := hE
    refine Or.inr ⟨m + 1, e, Z, ⟨by omega, h2, by omega, z1, z2⟩, ?_⟩
    unfold val at H ⊢
    rw [hC1]
    rcases h2 with rfl | rfl <;> push_cast at H ⊢ <;> linarith
  have hc' : c' β N 0 (q - 2 * m) (h + m) ≤ c' β N 3 (q - 2 * m) (h + m) := by
    apply c'_le <;> norm_num [kap, lam] <;> linarith
  have hE : ∃ Z, Z ≤ ζ2 + 2 * m ∧ Z ≤ q - 2 * m - 0 - 2 * e ∧
      E (0 + e) (q - 2 * m - e) (h + m) Z ≤ cost + 9 * m := by
    have hqm : (q : ℚ) ≤ 2 * m + 2 := by exact_mod_cast (by omega : q ≤ 2 * m + 2)
    rcases eq_or_lt_of_le h3 with h0 | h0
    · refine ⟨min (ζ2 + 2 * m) (q - 2 * m - 0 - 2 * e), by omega, by omega, ?_⟩
      rw [E_zero (by omega)]; linarith
    · have hu1 : q - 2 * m - e = 1 := by omega
      by_cases hs : 1 - (0 + e) ≤ ζ2 + 2 * m
      · refine ⟨1 - (0 + e), hs, by omega, ?_⟩
        rw [hu1, E_unit]; linarith
      · obtain rfl : e = 0 := by omega
        obtain rfl : m = 0 := by omega
        obtain rfl : q = 1 := by omega
        push_cast at hc
        refine ⟨0, by omega, by omega, E_le (by push_cast; linarith) fun _ => ?_⟩
        rw [raw_eq]
        norm_num [par] at hc ⊢
        linarith
  obtain ⟨Z, z1, z2, hE⟩ := hE
  refine Or.inr ⟨m, e, Z, ⟨h1, h2, h3, z1, z2⟩, ?_⟩
  have he : (0 : ℚ) ≤ e := by exact_mod_cast (by omega : 0 ≤ e)
  have hec := mul_le_mul_of_nonneg_left hc' he
  unfold val at H ⊢
  linarith

end DijkstraThree.Pot
