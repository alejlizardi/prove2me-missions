import Definitions.Def_FMS1_Even_RE
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

namespace Cycbp

theorem adj_rE_bip (k : ℕ) (hk : 4 ≤ k) (heven : Even k) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      Fintype.card V ≤ n → G.Connected → k + 1 ≤ Fintype.card V → 0 < runTime k G →
      ∀ (c : G.Coloring Bool) (x y : V), c x ≠ c y → (proc k G (rE n k)).Adj x y := by sorry

end Cycbp
