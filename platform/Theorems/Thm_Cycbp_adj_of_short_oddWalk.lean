import Definitions.Def_Cycbp_Basic

namespace Cycbp

open SimpleGraph

universe u

namespace ShortAux

variable {V : Type u}

end ShortAux

open ShortAux in
theorem adj_of_short_oddWalk {V : Type u} [Fintype V] {k : ℕ} (hk : 4 ≤ k) (heven : Even k)
    {G : SimpleGraph V} (hconn : G.Connected) (hcard : k + 1 ≤ Fintype.card V)
    (hτ : 0 < runTime k G) {x y : V} (hxy : x ≠ y) (w : G.Walk x y) (hw : Odd w.length)
    {L : ℕ} (hL : w.length ≤ L) :
    (proc k G (2 + (k + L + 2) ^ 2)).Adj x y := by sorry

end Cycbp
