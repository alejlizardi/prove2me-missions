import Definitions.Def_Cycbp_CyclePend
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

namespace Cycbp

universe u

theorem stable_adj_of_oddWalk {V : Type u} [Fintype V] {k : ℕ} (hk : 0 < k) (hk4 : 4 ≤ k)
    (heven : Even k) {S : SimpleGraph V} (hst : step k S = S) (hconn : S.Connected)
    (hcard : k + 1 ≤ Fintype.card V) {c : Fin k → V} (hc : Function.Injective c)
    (hcyc : CycOf hk c S) {x y : V} (hxy : x ≠ y) (w : S.Walk x y) (hw : Odd w.length) :
    S.Adj x y := by sorry

end Cycbp
