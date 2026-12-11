import Definitions.Def_FMS1_Even_Upper_NonBip_Fold

namespace Cycbp

universe u

namespace MidEdgeAux

variable {V : Type u} {G : SimpleGraph V} {k : ℕ} {u : ℕ → V} {L c : ℕ}

theorem step_path (hk : 4 ≤ k) (hf : FoldWalk G u L c) {i : ℕ} {S : ℕ}
    (hkS : k = 2 * S + 2) (h0 e e2 : ℕ) (hee : (e = 0 ∧ e2 = k - 1) ∨ (e = k - 1 ∧ e2 = 0))
    (hi : 1 ≤ i)
    (hroomL : e + (h0 + S * (k - 1) ^ i) ≤ c) (hroomR : c + e2 + (h0 + S * (k - 1) ^ i) ≤ L)
    (hcross : (proc k G i).Adj (u (c - e - h0)) (u (c + e2 + h0))) :
    (proc k G (i + 1)).Adj (u (c - e - (h0 + S * (k - 1) ^ i)))
      (u (c + e2 + (h0 + S * (k - 1) ^ i))) := by sorry

end MidEdgeAux

end Cycbp
