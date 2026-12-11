import Definitions.Def_Cycbp_Basic
import Mathlib.Data.List.GetD

namespace Cycbp

universe u

theorem stable_clique_half {V : Type u} [Fintype V] {k : ℕ} (hk4 : 4 ≤ k) (heven : Even k)
    {S : SimpleGraph V} (hst : step k S = S) (s : V → Bool)
    (hcross : ∀ x y, x ≠ y → s x ≠ s y → S.Adj x y)
    (hsz : ∀ b : Bool, k ≤ 2 * (Finset.univ.filter (fun v => s v = b)).card)
    {b : Bool} {z z' : V} (hz : s z = b) (hz' : s z' = b) (hzz : S.Adj z z')
    {y y' : V} (hy : s y = !b) (hy' : s y' = !b) (hyy : y ≠ y') : S.Adj y y' := by sorry

end Cycbp
