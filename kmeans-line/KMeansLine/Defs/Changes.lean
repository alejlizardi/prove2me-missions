import Mathlib.Order.Interval.Finset.Nat

namespace KMeansLine

/-- The number of sign changes of the word `s A, s (A+1), ..., s B`: the number of `j` with
`A < j ≤ B` and `s (j-1) ≠ s j`. It is counted through the left index `j - 1`, which runs over
`A ≤ j - 1 < B`, so that no natural subtraction occurs. Only values of `s` on `[A, B]` matter. -/
def changes (A B : ℕ) (s : ℕ → Bool) : ℕ :=
  ((Finset.Ico A B).filter (fun j => s j ≠ s (j + 1))).card

end KMeansLine
