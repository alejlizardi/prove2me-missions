import DijkstraThree.Upper.AStar
import DijkstraThree.Upper.LFacts

/-! # Small helpers for `9 ≤ n ≤ 70` -/

namespace DijkstraThree.Up

theorem start_word_len {n : ℕ} (x : Config n) (hn : 1 ≤ n) : (word x).length + 1 = n := by
  simp [word]; omega

theorem F_aStar_nonneg (n : ℕ) (hn : 9 ≤ n) (hn' : n ≤ 70) : 0 ≤ F n (aStar n) := by
  obtain ⟨h0, h1, -⟩ := up_aStar_adm n hn hn'
  have a0 : (0 : ℚ) ≤ aStar n := by exact_mod_cast h0
  have a1 : 3 * (aStar n : ℚ) + 2 ≤ n := by exact_mod_cast h1
  have : (9 : ℚ) ≤ n := by exact_mod_cast hn
  unfold F; nlinarith [mul_nonneg a0 (sub_nonneg.2 a1)]

theorem int_fin (n k : ℕ) (l y : ℚ) (hl : IsL n l) (h : (k : ℚ) ≤ y) (h3 : y < l + 1) : (k : ℚ) ≤ l := by
  obtain ⟨z, rfl⟩ := up_isL_int n l hl
  have : (k : ℚ) < z + 1 := h.trans_lt h3
  have : (k : ℤ) < z + 1 := by exact_mod_cast this
  exact_mod_cast (by omega : (k : ℤ) ≤ z)

end DijkstraThree.Up
