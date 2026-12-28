import DijkstraThree.Upper.StartTools

namespace DijkstraThree.Up

/-- The numbers `2a = 2q - 2h - 6m - τ` have the parity of `τ`, the residue of `N` mod 3, and the range
of `Occ`. -/
theorem up_start_occ (x : Sym) (s N p q h : ℤ) (hs : (x = .L ∧ s = (1 + p - q) % 3) ∨ (x = .R ∧ s = (-1 + p - q) % 3))
    (hN : 1 + p + q + h = N) (hp : 0 ≤ p) (hq : 0 ≤ q) (hh : 0 ≤ h) (m : ℤ) (hm : 0 ≤ m)
    (hmq : 2 * m ≤ q) : Occ N (tau x s) (2 * q - 2 * h - 6 * m - tau x s) := by
  have hs3 : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := tau_vals
  unfold Occ
  rcases hs with ⟨rfl, hs⟩ | ⟨rfl, hs⟩ <;> rcases hs3 with rfl | rfl | rfl <;>
    simp only [t1, t2, t3, t4, t5, t6] <;> omega

end DijkstraThree.Up
