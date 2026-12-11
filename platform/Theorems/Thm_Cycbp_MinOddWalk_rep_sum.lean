import Definitions.Def_FMS1_Even_Upper_NonBip_RepSum

namespace Cycbp

universe u

namespace RepSumAux

variable {V : Type u}

end RepSumAux

open RepSumAux in
theorem MinOddWalk.rep_sum {V : Type u} {G : SimpleGraph V} {x y : V} {L : ℕ} {u : ℕ → V}
    (h : MinOddWalk G x y L u) {p q p' q' : ℕ} (hpq : p < q) (hq : q ≤ L) (he : u p = u q)
    (hpq' : p' < q') (hq' : q' ≤ L) (he' : u p' = u q') : p + q = p' + q' := by sorry

end Cycbp
