import DijkstraThree.Upper.StartLe
import DijkstraThree.Upper.Large

namespace DijkstraThree.Up

/-- The start for `n ≥ 71`: `Ψ ≤ L(n)`. -/
theorem up_start_large (n : ℕ) (hn : 71 ≤ n) (l : ℚ) (hl : IsL n l) (w : List Sym)
    (hw : w.length + 1 = n) (h2 : 2 ≤ letters w) : Psi (Pot.F (3 / 5) ((n : ℤ) - 1)) w ≤ l := by
  have hN : (w.length : ℤ) = (n : ℤ) - 1 := by omega
  rcases up_start_le (3/5) w (by omega) h2 with h | ⟨τ, A, ho, h⟩
  · rw [hN] at h; exact h.trans (up_L1 n hn l hl).2
  · rw [hN] at ho h
    rcases h with h | h | h
    · exact h.trans (up_g0_large n hn l hl τ A ho)
    · rcases Int.emod_two_eq_zero_or_one τ with ht | ht
      · exact h.trans (up_g1_even n hn l hl τ A ho ht)
      · exact h.trans (up_g1_odd n hn l hl τ A ho ht)
    · exact h.trans (up_gC_large n hn l hl τ A ho)

end DijkstraThree.Up
