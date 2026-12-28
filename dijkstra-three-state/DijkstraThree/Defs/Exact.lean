import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Int.ModEq
import Mathlib.Order.Bounds.Basic

namespace DijkstraThree

/-- `F(n,a) = (11n^2 - 27n - 8 + a(2n + 17 - 21a))/6`, computed in the rational numbers, so
subtraction and division are exact. -/
def F (n : ℕ) (a : ℤ) : ℚ :=
  (11 * (n : ℚ) ^ 2 - 27 * (n : ℚ) - 8 + (a : ℚ) * (2 * (n : ℚ) + 17 - 21 * (a : ℚ))) / 6

/-- The integers `a` over which the maximum `L(n)` is taken: `a ≥ 0`, `3a + 2 ≤ n` and
`2a = n - 1 (mod 3)`. The conditions are stated in the integers, so `n - 1` does not truncate. -/
def admissible (n : ℕ) : Set ℤ :=
  {a : ℤ | 0 ≤ a ∧ 3 * a + 2 ≤ (n : ℤ) ∧ 2 * a ≡ (n : ℤ) - 1 [ZMOD 3]}

/-- `IsL n l` says that `l` is the source's `L(n)`: `l` is the maximum of `F(n,a)` over the
admissible integers `a`, that is, `l = F(n,a)` for some admissible `a` and `F(n,a) ≤ l` for every
admissible `a`. There is at most one such `l`, and none when no `a` is admissible. -/
def IsL (n : ℕ) (l : ℚ) : Prop :=
  IsGreatest (F n '' admissible n) l

end DijkstraThree
