import Mathlib.Algebra.Field.Rat

namespace DijkstraThree

/-- The formula of Kimoto, Tsuchiya and Kikuno (2009), meant for `n ≥ 9`:
* `(11n^2 - 25n - 12)/6` if `n = 0 mod 3`;
* `(11n^2 - 27n - 8)/6` if `n = 1 mod 3`;
* `(11n^2 - 23n - 58)/6` if `n = 2 mod 3`.

It is computed in the rational numbers, so subtraction and division are exact. This is only the
formula; the conjecture that it equals the worst-case number of steps is written out in
`thm_conj_false`. -/
def formula2009 (n : ℕ) : ℚ :=
  if n % 3 = 0 then
    (11 * (n : ℚ) ^ 2 - 25 * (n : ℚ) - 12) / 6
  else if n % 3 = 1 then
    (11 * (n : ℚ) ^ 2 - 27 * (n : ℚ) - 8) / 6
  else
    (11 * (n : ℚ) ^ 2 - 23 * (n : ℚ) - 58) / 6

end DijkstraThree
