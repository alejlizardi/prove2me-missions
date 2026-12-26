import Definitions.Def_RhoMinK_Basic

namespace RhoMinK

theorem rhoMinK_mul_le_of_pow_lt (k n : ℕ) (hk : 3 ≤ k) (hn : 2 ≤ n) (p q : ℕ)
    (hpq : n ^ q < 2 ^ p) : rhoMinK k n * q ≤ (12 * 2 ^ k - 4) * p := by sorry

end RhoMinK
