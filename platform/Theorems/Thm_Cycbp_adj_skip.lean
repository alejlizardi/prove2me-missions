import Definitions.Def_Cycbp_Basic

namespace Cycbp

universe u

theorem adj_skip {V : Type u} {G : SimpleGraph V} {k : ℕ} (hk : 3 ≤ k) (i : ℕ) {u : ℕ → V} {p : ℕ}
    (hadj : ∀ t, t < (k - 1) ^ i → G.Adj (u (p + t)) (u (p + t + 1)))
    (hinj : ∀ s t, s ≤ (k - 1) ^ i → t ≤ (k - 1) ^ i → u (p + s) = u (p + t) → s = t) :
    (proc k G i).Adj (u p) (u (p + (k - 1) ^ i)) := by sorry

end Cycbp
