import Definitions.Def_FMS1_Even_RE
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

namespace Cycbp

theorem adj_rE_nonbip (k : ℕ) (hk : 4 ≤ k) (heven : Even k) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      Fintype.card V ≤ n → G.Connected → k + 1 ≤ Fintype.card V → 0 < runTime k G →
      ¬ G.Colorable 2 → ∀ x y : V, x ≠ y → (proc k G (rE n k)).Adj x y := by sorry

end Cycbp
