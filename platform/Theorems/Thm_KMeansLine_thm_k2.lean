import Definitions.Def_KMeansLine_Run

namespace KMeansLine

theorem thm_k2 {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) (hx : StrictMono x)
    (T : ℕ) (b : ℕ → State n 2) (hrun : IsRun x T b) :
    T ≤ 1 + 2 * (n - 2) := by sorry

end KMeansLine
