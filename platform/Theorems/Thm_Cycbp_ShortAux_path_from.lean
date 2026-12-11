import Definitions.Def_Cycbp_PathFn

namespace Cycbp

open SimpleGraph

universe u

namespace ShortAux

variable {V : Type u}

theorem path_from [Fintype V] {G G1 : SimpleGraph V} {k : ℕ} (hk : 2 ≤ k) (hconn : G.Connected)
    (hle : G ≤ G1) {f : ℕ → V} {a b : V} (hf : IsPathFn G k f a b) (hab : G1.Adj a b) (x : V) :
    ∃ g : ℕ → V, ∃ z, IsPathFn G1 k g x z := by sorry

end ShortAux

end Cycbp
