import DijkstraThree.Upper.StartId

namespace DijkstraThree.Up

/-- The start against `CAP`: (7) with `m = 0`, where `a - N/3 = w`. -/
theorem up_start_cap (x : Sym) (s N p q h : ℤ) (hs : (x = .L ∧ s = (1 + p - q) % 3) ∨ (x = .R ∧ s = (-1 + p - q) % 3))
    (hN : 1 + p + q + h = N) :
    U x s N p q h ≤ Pot.CAP N (tau x s) q h + gC N (tau x s) (2 * q - 2 * h - tau x s) := by
  have h1 := up_start_id x s N p q h hs hN 0
  rw [show 2 * q - 2 * h - 6 * 0 - tau x s = 2 * q - 2 * h - tau x s by ring] at h1
  have h6 : Pot.C N (tau x s) q h 0 = 0 := by rw [Pot.C_eq]; simp
  have h2 : Pot.w N (tau x s) q h = ((2 * q - 2 * h - tau x s : ℤ) : ℚ) / 2 - (N : ℚ) / 3 := by
    unfold Pot.w; push_cast; ring
  unfold Pot.CAP gC
  rw [h2]
  nlinarith [sq_nonneg (h : ℚ)]

end DijkstraThree.Up
