import Definitions.Def_Cycbp_PathFn

namespace Cycbp

universe u

theorem adj_of_oddWalk_cycle {V : Type u} [Fintype V] {k : ℕ} (hk : 4 ≤ k) (heven : Even k)
    {H : SimpleGraph V} (hconn : H.Connected) (hcard : k + 1 ≤ Fintype.card V)
    {f : ℕ → V} {a b : V} (hf : IsPathFn H k f a b) (hab : H.Adj a b)
    {x y : V} (hxy : x ≠ y) (w : H.Walk x y) (hw : Odd w.length) :
    (proc k H (Fintype.card V ^ 2)).Adj x y := by sorry

end Cycbp
