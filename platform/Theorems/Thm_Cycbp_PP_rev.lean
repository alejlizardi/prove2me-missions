import Definitions.Def_Cycbp_PathRound
import Mathlib.Tactic.LinearCombination

namespace Cycbp

open SimpleGraph

theorem PP_rev (k n i : ℕ) (x y : Fin n) :
    (PP k n i).Adj (Fin.rev x) (Fin.rev y) ↔ (PP k n i).Adj x y := by sorry

end Cycbp
