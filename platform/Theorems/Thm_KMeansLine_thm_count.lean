import Definitions.Def_KMeansLine_Crossing

namespace KMeansLine

theorem thm_count {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) (x : Fin n → ℝ) (hx : StrictMono x)
    (T : ℕ) (b : ℕ → State n k) (hrun : IsRun x T b)
    (i p : ℕ) (hi : 0 < i) (hik : i < k) (hp : 1 ≤ p) (hpn : p ≤ n)
    (d : Direction) (z : ℝ) :
    crossCountRight x T b d i p z ≤ k / 2 ∧ crossCountLeft x T b d i p z ≤ k / 2 := by sorry

end KMeansLine
