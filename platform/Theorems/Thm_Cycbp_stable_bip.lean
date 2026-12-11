import Definitions.Def_Cycbp_CyclePend

namespace Cycbp

universe u

theorem stable_bip {V : Type u} [Fintype V] {k : ℕ} (hk : 0 < k) (hk4 : 4 ≤ k) (heven : Even k)
    {S : SimpleGraph V} (hst : step k S = S) (hconn : S.Connected)
    (hcard : k + 1 ≤ Fintype.card V) {c : Fin k → V} (hc : Function.Injective c)
    (hcyc : CycOf hk c S) :
    ∃ s : V → Bool, (∀ x y, x ≠ y → s x ≠ s y → S.Adj x y) ∧
      ∀ b : Bool, k ≤ 2 * (Finset.univ.filter (fun v => s v = b)).card := by sorry

end Cycbp
