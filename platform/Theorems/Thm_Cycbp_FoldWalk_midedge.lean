import Definitions.Def_FMS1_Even_Upper_NonBip_Fold

namespace Cycbp

universe u

namespace MidEdgeAux

variable {V : Type u} {G : SimpleGraph V} {k : ℕ} {u : ℕ → V} {L c : ℕ}

end MidEdgeAux

open MidEdgeAux in
theorem FoldWalk.midedge {V : Type u} {G : SimpleGraph V} {k : ℕ} (hk : 4 ≤ k) (heven : Even k)
    {u : ℕ → V} {L c : ℕ} (hf : FoldWalk G u L c) {i h : ℕ} (hi : 1 ≤ i)
    (hh : 2 * h + (k - 1) = (k - 1) ^ i) :
    (h ≤ c → c + h + (k - 1) ≤ L → (proc k G i).Adj (u (c - h)) (u (c + h + (k - 1)))) ∧
    (h + (k - 1) ≤ c → c + h ≤ L → (proc k G i).Adj (u (c - h - (k - 1))) (u (c + h))) := by sorry

end Cycbp
