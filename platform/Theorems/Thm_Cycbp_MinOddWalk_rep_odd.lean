import Definitions.Def_FMS1_Even_Upper_NonBip_Fold

namespace Cycbp

universe u

theorem MinOddWalk.rep_odd {V : Type u} {G : SimpleGraph V} {x y : V} {L : ℕ} {u : ℕ → V}
    (h : MinOddWalk G x y L u) {p q : ℕ} (hpq : p < q) (hq : q ≤ L) (he : u p = u q) :
    Odd (q - p) := by sorry

end Cycbp
