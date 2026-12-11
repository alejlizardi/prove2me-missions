import Definitions.Def_FMS1_Even_Upper_NonBip_Fold
import Mathlib.Data.Fintype.Card

namespace Cycbp

universe u

theorem FoldWalk.card_arms {V : Type u} [Fintype V] {G : SimpleGraph V} {u : ℕ → V} {L c : ℕ}
    (h : FoldWalk G u L c) (hcL : c < L) (hL : L ≤ 2 * c + 1) (h3 : 3 ≤ L) (hne : u 0 ≠ u L) :
    c + 2 ≤ Fintype.card V ∧ L - c + 2 ≤ Fintype.card V := by sorry

end Cycbp
