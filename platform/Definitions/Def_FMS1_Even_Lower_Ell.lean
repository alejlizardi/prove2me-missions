import Definitions.Def_FMS1_Even_RE

/-!
# Support definition `evl.ell`: `ℓ(n,k)` (main.tex (4.7)) in natural-number form

`ℓ = ((k−1)^(r−1) − (k−1))/2 − F' − 1` with `F' = k²/2 − 3k + 2` and `r = rE n k` equals
`((k−1)^(r−1) + 5k − 5 − k²)/2`, since `−(k−1) − 2F' − 2 = 5k − 5 − k²`. In ℕ this is
`((k−1)^(r−1) + 5k − 5 − k²) / 2` (truncated subtraction parses as `((b^(r−1) + 5k) − 5) − k²`);
for even `k` and `n` large (`ell_arith`) nothing truncates and the division is exact.
-/

namespace Cycbp

/-- `ℓ(n,k) = ((k−1)^(r−1) + 5k − 5 − k²)/2` with `r = rE n k`. -/
def ellE (n k : ℕ) : ℕ := ((k - 1) ^ (rE n k - 1) + 5 * k - 5 - k ^ 2) / 2

end Cycbp
