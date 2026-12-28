import DijkstraThree.Upper.StartTools

namespace DijkstraThree.Up

/-- Identity (7), with the larger `k_0` of each `τ`: `U` is at most
`C_τ(q,h;m)` plus a function of `N`, `τ` and `a = q - 3m - h - τ/2`. -/
theorem up_start_id (x : Sym) (s N p q h : ℤ) (hs : (x = .L ∧ s = (1 + p - q) % 3) ∨ (x = .R ∧ s = (-1 + p - q) % 3))
    (hN : 1 + p + q + h = N) (m : ℤ) :
    U x s N p q h ≤ Pot.C N (tau x s) q h m + gBase N (tau x s) (2 * q - 2 * h - 6 * m - tau x s)
      - (h : ℚ) ^ 2 := by
  subst hN
  have hs3 : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  have hx : x = .L ∨ x = .R := hs.imp And.left And.left
  clear hs
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := tau_vals
  have hne : ¬ (Sym.R = Sym.L) := by decide
  rcases hx with rfl | rfl <;> rcases hs3 with rfl | rfl | rfl <;>
    norm_num [hne, U, st, Wref, front, theta, gRef, Pot.C_eq, t1, t2, t3, t4, t5, t6, gBase, Fh, Pot.par, k0] <;>
    linarith

end DijkstraThree.Up
