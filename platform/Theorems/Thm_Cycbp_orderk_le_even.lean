import Definitions.Def_Cycbp_Basic

namespace Cycbp

open SimpleGraph

universe u

variable {k : ℕ}

theorem orderk_le_even {V : Type u} [Fintype V] (hk6 : 6 ≤ k) (hke : k % 2 = 0) (G : SimpleGraph V)
    (hV : Fintype.card V = k) : runTime k G ≤ k / 2 + 1 := by sorry

end Cycbp
