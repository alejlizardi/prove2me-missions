import Definitions.Def_Cycbp_Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# Support definition `ev.re`: the even exponent `rE n k = ⌈log_{k−1}(2n + k² − 5k)⌉`

`rE n k := Nat.clog (k - 1) (2 * n + k ^ 2 - 5 * k)`, with ℕ-subtraction parsed as
`(2 * n + k ^ 2) - 5 * k`. For `k ≥ 5` the subtraction never truncates (`k² ≥ 5k`); for `k = 4` it
truncates only at `n ∈ {0, 1}` (true values −4, −2), where `rE` is `Nat.clog 3 0 = 0`.
So for `4 ≤ k` and `2 ≤ n` the ℕ argument equals the integer `2n + k² − 5k` (`rE_arg_cast`).
Values: `k = 4`: `rE n 4 = 0, 0, 0, 1, 2, 2, 2, 3, …` for `n = 0, 1, 2, …`.
-/

namespace Cycbp

/-- The even exponent r(n,k) = ⌈log_{k−1}(2n + k² − 5k)⌉, as `Nat.clog`. -/
def rE (n k : ℕ) : ℕ := Nat.clog (k - 1) (2 * n + k ^ 2 - 5 * k)

end Cycbp
