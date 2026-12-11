import Definitions.Def_Cycbp_Sylvester
import Definitions.Def_FMS1_Even_Upper_NonBip_Fold

namespace Cycbp

universe u

theorem FoldWalk.long_chain {V : Type u} {G : SimpleGraph V} {k : ℕ} (hk : 4 ≤ k) (heven : Even k)
    {u : ℕ → V} {L c : ℕ} (hf : FoldWalk G u L c) (hcL : c < L) (hL : L ≤ 2 * c + 1)
    (hne : u 0 ≠ u L) {i B h t j0 j0' : ℕ} (hi : 3 ≤ i) (hB : B = (k - 1) ^ (i - 1))
    (hh : 2 * h + (k - 1) = B) (ht : 2 * t + 4 = k)
    (hj : (j0 = h ∧ j0' = h + (k - 2)) ∨ (j0 = h + (k - 1) ∧ j0' + 1 = h))
    (hjt : j0 + t * B < L - 1 - c) (hjt' : j0' + t * B < L - 1 - c)
    (hv : InSig k ((B : ℤ) - ((c : ℤ) - ((j0 : ℤ) + t * B))))
    (hw : InSig k ((B : ℤ) - (((L : ℤ) - 1 - c) - ((j0' : ℤ) + t * B))))
    (hrv : 2 * (k - 1) ≤ c + 1) (hrw : 2 * (k - 1) ≤ L - c) :
    (proc k G i).Adj (u 0) (u L) := by sorry

end Cycbp
