import Definitions.Def_KMeansLine_V

namespace KMeansLine

theorem lem_2 {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) (x : Fin n → ℝ) (hx : StrictMono x)
    (i p : ℕ) (hi : 0 < i) (hik : i < k) (hp : 1 ≤ p) (hpn : p ≤ n)
    (z : ℝ) (hz : ∀ r : Fin n, r.val + 1 = p → x r < z) (β : Barrier x k i p z)
    (b b' : State n k) (hstep : IsStep x b b') :
    V β b' ≤ V β b := by sorry

end KMeansLine
