import Definitions.Def_Cycbp_LemmaC

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

section Cycle

variable {k : ℕ}

theorem step_top_of_square (hk5 : 5 ≤ k) {G : SimpleGraph (Fin k)} (hc : Cyc (by omega) G)
    (hsq : ∀ s, Chord (by omega) G s) : step k G = ⊤ := by sorry

end Cycle

end Cycbp
