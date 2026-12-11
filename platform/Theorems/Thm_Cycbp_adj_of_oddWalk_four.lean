import Definitions.Def_Cycbp_Basic

namespace Cycbp

open SimpleGraph

universe u

theorem adj_of_oddWalk_four {V : Type u} [Fintype V] (G : SimpleGraph V) (x y : V) (hxy : x ≠ y)
    (w : G.Walk x y) (hw : Odd w.length) (i : ℕ) (hi : 2 * Fintype.card V - 4 ≤ 3 ^ i) :
    (proc 4 G i).Adj x y := by sorry

end Cycbp
