import Definitions.Def_Cycbp_ChordBase

namespace Cycbp

open SimpleGraph

universe u

variable {k : ℕ}

theorem cyc_nbrs (hk2 : 2 ≤ k) (s : ℤ) (w : Fin k) (h : (Jg k 1).Adj (cv (by omega) s) w) :
    w = cv (by omega) (s - 1) ∨ w = cv (by omega) (s + 1) := by sorry

end Cycbp
