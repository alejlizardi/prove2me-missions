import Definitions.Def_FMS1_Even_Upper_NonBip_Fold

namespace Cycbp

universe u

theorem FoldWalk.longwalk {V : Type u} {G : SimpleGraph V} {k : ℕ} (hk : 4 ≤ k) (heven : Even k)
    {u : ℕ → V} {L c : ℕ} (hf : FoldWalk G u L c) (hodd : Odd L) (hcL : c < L) (hL : L ≤ 2 * c + 1)
    (hne : u 0 ≠ u L) {i : ℕ} (hi : 2 * k ^ 3 ≤ (k - 1) ^ (i - 1)) (hlong : (k - 1) ^ i < L + k ^ 3)
    (harm : 2 * ((c : ℤ) + 2) + (k : ℤ) ^ 2 - 5 * k ≤ ((k : ℤ) - 1) ^ i)
    (harm' : 2 * ((L : ℤ) - c + 2) + (k : ℤ) ^ 2 - 5 * k ≤ ((k : ℤ) - 1) ^ i) :
    (proc k G i).Adj (u 0) (u L) := by sorry

end Cycbp
