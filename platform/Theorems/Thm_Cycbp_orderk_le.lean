import Definitions.Def_Cycbp_Basic

namespace Cycbp

open SimpleGraph

universe u

variable {k : ℕ}

theorem orderk_le {V : Type u} [Fintype V] (hk5 : 5 ≤ k) (hko : k % 2 = 1) (G : SimpleGraph V)
    (hV : Fintype.card V = k) : runTime k G ≤ (k + 1) / 2 := by sorry

end Cycbp
