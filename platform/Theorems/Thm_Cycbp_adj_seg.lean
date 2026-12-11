import Definitions.Def_Cycbp_Sylvester

namespace Cycbp

universe u

theorem adj_seg {V : Type u} {G : SimpleGraph V} {k : ℕ} (hk : 4 ≤ k) (heven : Even k) {m : ℕ}
    (hm : 2 * (k - 1) ≤ m) {u : ℕ → V} {p0 : ℕ}
    (hadj : ∀ t, t + 1 < m → G.Adj (u (p0 + t)) (u (p0 + t + 1)))
    (hinj : ∀ s t, s < m → t < m → u (p0 + s) = u (p0 + t) → s = t)
    {a a' i : ℕ} (ha : p0 ≤ a) (haa : a < a') (ha' : a' < p0 + m) (hi : 1 ≤ i)
    (hX : InSig k (((k : ℤ) - 1) ^ i - ((a' : ℤ) - a))) :
    (proc k G i).Adj (u a) (u a') := by sorry

end Cycbp
