import DijkstraThree.Upper.RunPsi
import DijkstraThree.Upper.GoodF
import DijkstraThree.Upper.StartSmall
import DijkstraThree.Upper.SmallTools
import DijkstraThree.LowerBd.IsLExists

namespace DijkstraThree.Up

/-- `T(n) ≤ L(n)` for `9 ≤ n ≤ 70` except `n = 10, 11, 13, 16, 19, 22, 25`, by the explicit potential
with `β(n)`. -/
theorem up_small_pot (n : ℕ) (hn : 9 ≤ n) (hn' : n ≤ 70) (hne : n ∉ [10, 11, 13, 16, 19, 22, 25]) :
    ∃ l : ℚ, IsL n l ∧ ∀ (k : ℕ) (x : ℕ → Config n), IsRun k x → (k : ℚ) ≤ l := by
  obtain ⟨l, hl⟩ := low_isL_exists n (by omega)
  refine ⟨l, hl, fun k x hx => ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact_mod_cast (F_aStar_nonneg n hn hn').trans (hl.2 ⟨_, up_aStar_adm n hn hn', rfl⟩)
  · have hb : 3 / 5 ≤ betaOf n ∧ betaOf n ≤ 7 / 10 := by unfold betaOf; split_ifs <;> norm_num
    have hF : Pot.FIneq (betaOf n) ((n : ℤ) - 1) := by
      unfold betaOf; split_ifs with h h
      · subst h; exact Pot.fIneq_70
      · exact Pot.fIneq_64 _ (by omega)
      · exact Pot.fIneq_35 _ (by omega)
    obtain ⟨h2, h⟩ := up_run_le_psi hn (up_good_pot _ _ hb.1 hb.2 (by omega) hF) hk hx
    exact int_fin n k l _ hl h (up_start_small n hn hn' hne l hl _ (start_word_len _ (by omega)) h2)

end DijkstraThree.Up
