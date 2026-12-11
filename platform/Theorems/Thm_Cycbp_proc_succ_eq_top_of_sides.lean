import Definitions.Def_Cycbp_PathFn

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem proc_succ_eq_top_of_sides {k : ℕ} (hk : 6 ≤ k) (heven : Even k) {H : SimpleGraph V}
    (c : V → Bool) {R : ℕ → V} {a b : V} (hR : IsPathFn H k R a b)
    (hRc : ∀ i, i + 1 < k → c (R i) ≠ c (R (i + 1))) {u v : V} (huv : H.Adj u v)
    (hcuv : c u = c v) {ρ : ℕ} (hρ : 2 ≤ ρ)
    (hfull : ∀ p q, c p ≠ c q → (proc k H ρ).Adj p q) : proc k H (ρ + 1) = ⊤ := by sorry

end Cycbp
