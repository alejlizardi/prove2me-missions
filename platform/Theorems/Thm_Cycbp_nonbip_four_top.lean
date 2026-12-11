import Definitions.Def_Cycbp_Basic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

namespace Cycbp

open SimpleGraph

universe u

theorem nonbip_four_top {V : Type u} [Fintype V] (G : SimpleGraph V) (hconn : G.Connected)
    (hnb : ¬ G.Colorable 2) : proc 4 G (Nat.clog 3 (2 * Fintype.card V - 4)) = ⊤ := by sorry

end Cycbp
