import Definitions.Def_KMeansLine_Run

namespace KMeansLine

theorem thm_main {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) (x : Fin n → ℝ) (hx : StrictMono x)
    (T : ℕ) (b : ℕ → State n k) (hrun : IsRun x T b) :
    T ≤ 1 + 2 * (k - 1) * (k / 2) * ((n - k + 2) ^ 2 / 4) := by sorry

end KMeansLine
