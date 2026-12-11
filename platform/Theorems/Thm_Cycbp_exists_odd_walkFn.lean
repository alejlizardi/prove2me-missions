import Definitions.Def_FMS1_Even_Upper_NonBip_Fold
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

namespace Cycbp

universe u

theorem exists_odd_walkFn {V : Type u} {G : SimpleGraph V} (hconn : G.Connected)
    (hnb : ¬ G.Colorable 2) (x y : V) :
    ∃ (L : ℕ) (u : ℕ → V), Odd L ∧ WalkFn G L u ∧ u 0 = x ∧ u L = y := by sorry

end Cycbp
