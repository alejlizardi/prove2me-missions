import Definitions.Def_Cycbp_PathFn
import Mathlib.Data.List.GetD

namespace Cycbp

universe u

theorem card_minus_two {V : Type u} [Fintype V] [DecidableEq V] (s : V → Bool) (b : Bool) (u w : V) :
    (Finset.univ.filter (fun v => s v = b)).card ≤
      (Finset.univ.filter (fun v => s v = b ∧ v ≠ u ∧ v ≠ w)).card + 2 := by sorry

end Cycbp
