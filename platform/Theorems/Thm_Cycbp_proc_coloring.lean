import Definitions.Def_Cycbp_Basic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

namespace Cycbp

universe u

theorem proc_coloring {V : Type u} {k : ℕ} (heven : Even k) {G : SimpleGraph V}
    (c : G.Coloring Bool) : ∀ (i : ℕ) (x y : V), (proc k G i).Adj x y → c x ≠ c y := by sorry

end Cycbp
