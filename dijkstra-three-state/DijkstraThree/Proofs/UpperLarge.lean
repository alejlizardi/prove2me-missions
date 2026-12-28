import DijkstraThree.Upper.RunPsi
import DijkstraThree.Upper.GoodF
import DijkstraThree.Upper.LFacts
import DijkstraThree.Upper.StartLarge
import DijkstraThree.Upper.SmallTools
import DijkstraThree.LowerBd.IsLExists
import DijkstraThree.Pot.P4F

namespace DijkstraThree

open Up

/-- `T(n) ≤ L(n)` for `n ≥ 71`: the maximum `L(n)` exists, and every run, from any configuration,
has at most `L(n)` steps. -/
theorem thm_upper_large (n : ℕ) (hn : 71 ≤ n) :
    ∃ l : ℚ, IsL n l ∧ ∀ (k : ℕ) (x : ℕ → Config n), IsRun k x → (k : ℚ) ≤ l := by
  obtain ⟨l, hl⟩ := low_isL_exists n (by omega)
  refine ⟨l, hl, fun k x hx => ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h3 := (up_L1 n hn l hl).2
    have : (71 : ℚ) ≤ n := by exact_mod_cast hn
    refine le_trans ?_ h3
    simp only [Fh]; push_cast; nlinarith
  · obtain ⟨h2, h⟩ := up_run_le_psi (by omega)
      (up_good_pot (3/5) _ le_rfl (by norm_num) (by omega) (Pot.fIneq_35 _ (by omega))) hk hx
    exact h.trans (up_start_large n hn l hl _ (start_word_len _ (by omega)) h2)

end DijkstraThree
