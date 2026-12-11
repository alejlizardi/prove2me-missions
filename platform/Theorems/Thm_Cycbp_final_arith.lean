import Mathlib.Tactic.LinearCombination

namespace Cycbp

theorem final_arith {k M lam bet : ℕ} {alp ell : ℤ} (hk : 4 ≤ k) (heven : Even k)
    (halp : -1 ≤ alp) (hlam : lam ≤ M)
    (hell : 2 * ell = ((k : ℤ) - 1) * (2 * M + 1) + 5 * k - 5 - (k : ℤ) ^ 2)
    (hrep : ell = lam * ((k : ℤ) - 1) - alp * ((k : ℤ) - 2) - bet * k) : False := by sorry

end Cycbp
