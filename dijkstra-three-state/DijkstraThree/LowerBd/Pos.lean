import DijkstraThree.LowerBd.Phase2Round
import Mathlib.Tactic.LinearCombination

namespace DijkstraThree

theorem wPos_Os (k : ℕ) : wPos (List.replicate k .O) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, wPos, ih, Sym.sgn]

theorem wPos_Ls (k : ℕ) : 2 * wPos (List.replicate k .L) = k * ((k : ℤ) - 1) := by
  induction k with
  | zero => simp [wPos]
  | succ k ih =>
    simp only [List.replicate_succ, wPos, mul_add, ih, Sym.sgn, List.length_replicate]
    push_cast; ring

theorem wPos_Rs (k : ℕ) : 2 * wPos (List.replicate k .R) = -(k * ((k : ℤ) - 1)) := by
  induction k with
  | zero => simp [wPos]
  | succ k ih =>
    simp only [List.replicate_succ, wPos, mul_add, ih, Sym.sgn, List.length_replicate]
    push_cast; ring

/-- `Pos` of the start word and of the end word. -/
theorem low_pos (a b h : ℕ) :
    2 * wPos ([.L] ++ Rs a ++ Ls b)
        = 2 * ((a : ℤ) + b) - (2 * a * b + a * (a - 1)) + b * (b - 1) ∧
      wPos (Os h ++ [.R, .O, .R]) = -2 := by
  constructor
  · have h1 := wPos_Ls b
    have h2 := wPos_Rs a
    simp only [wPos_append, bal_append, bal_cons, bal_nil, bal_Rs, wPos, Sym.sgn,
      List.length_replicate, List.length_nil]
    push_cast
    linear_combination h1 + h2
  · simp [wPos_append, wPos_Os, bal_Os, wPos, Sym.sgn]

end DijkstraThree
