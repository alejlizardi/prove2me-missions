import Definitions.Def_FMS1_Even_Upper_NonBip_MidPath

namespace Cycbp

universe u

namespace MidPathAux

variable {V : Type u} {G : SimpleGraph V}

theorem adj_arm {k b : ℕ} (hk : 3 ≤ k) (hb : k - 1 = b) {u : ℕ → V} {L c : ℕ}
    (hf : FoldWalk G u L c) {p d : ℕ} (hd : d = 1 ∨ d = b) (hpL : p + d ≤ L)
    (harm : p + d ≤ c ∨ c + 1 ≤ p) : (proc k G 1).Adj (u p) (u (p + d)) := by sorry

end MidPathAux

end Cycbp
