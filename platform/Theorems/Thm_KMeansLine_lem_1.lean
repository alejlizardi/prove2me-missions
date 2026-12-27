import Definitions.Def_KMeansLine_Barrier

namespace KMeansLine

theorem lem_1 {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) (x : Fin n → ℝ) (hx : StrictMono x)
    (i p : ℕ) (hi : 0 < i) (hik : i < k) (hp : 1 ≤ p) (hpn : p ≤ n)
    (z : ℝ) (hz : ∀ r : Fin n, r.val + 1 = p → x r < z) :
    Nonempty (Barrier x k i p z) := by sorry

end KMeansLine
