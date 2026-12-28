import DijkstraThree.Upper.RunPsi
import DijkstraThree.Upper.TabStart
import DijkstraThree.Upper.TabCheck
import DijkstraThree.Upper.SmallTools
import DijkstraThree.LowerBd.IsLExists

namespace DijkstraThree.Up

/-- `T(n) ≤ L(n)` for `n = 10, 11, 13, 16, 19, 22, 25`, by a tabulated potential. -/
theorem up_small_tab (n : ℕ) (hn : n ∈ [10, 11, 13, 16, 19, 22, 25]) :
    ∃ l : ℚ, IsL n l ∧ ∀ (k : ℕ) (x : ℕ → Config n), IsRun k x → (k : ℚ) ≤ l := by
  have hr : 9 ≤ n ∧ n ≤ 70 := by simp at hn; omega
  obtain ⟨l, hl⟩ := low_isL_exists n hr.1
  have h1 : F n (aStar n) ≤ l := hl.2 ⟨_, up_aStar_adm n hr.1 hr.2, rfl⟩
  refine ⟨l, hl, fun k x hx => ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact_mod_cast (F_aStar_nonneg n hr.1 hr.2).trans h1
  · have hT := up_tab_check n hn
    obtain ⟨h2, h⟩ := up_run_le_psi hr.1 (up_tab_good n _ hT) hk hx
    exact int_fin n k l _ hl h
      ((up_tab_start n _ hT _ (start_word_len _ (by omega)) h2).trans_le (by linarith))

end DijkstraThree.Up
