import Definitions.Def_Cycbp_LemmaC

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

section Cycle

variable {k : ℕ}

theorem chord_step (hk5 : 5 ≤ k) {G : SimpleGraph (Fin k)} (hc : Cyc (by omega) G) {j : ℕ}
    (hch : Chord (by omega) G j) : Chord (by omega) (step k G) (j + 1) := by sorry

end Cycle

end Cycbp
