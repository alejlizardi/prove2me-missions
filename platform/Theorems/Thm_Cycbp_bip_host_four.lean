import Definitions.Def_Cycbp_Basic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

namespace Cycbp

open SimpleGraph

universe u

theorem bip_host_four {V : Type u} [Fintype V] (G : SimpleGraph V) (hcol : G.Colorable 2) :
    runTime 4 G ≤ Nat.clog 3 (Fintype.card V - 2) := by sorry

end Cycbp
