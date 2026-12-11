import Definitions.Def_FMS1_Even_Upper_NonBip_Fold

namespace Cycbp

universe u

theorem FoldWalk.midwalk {V : Type u} {G : SimpleGraph V} {k : ℕ} (hk : 4 ≤ k) (heven : Even k)
    {u : ℕ → V} {L c : ℕ} (hf : FoldWalk G u L c) (hodd : Odd L) (hcL : c < L) (hL : L ≤ 2 * c + 1)
    (hne : u 0 ≠ u L) (hlarge : 4 * (k - 1) ^ 2 ≤ L) {i : ℕ} (hi : 2 ≤ i)
    (hmid : L + k ^ 3 ≤ (k - 1) ^ i) :
    (proc k G i).Adj (u 0) (u L) := by sorry

end Cycbp
