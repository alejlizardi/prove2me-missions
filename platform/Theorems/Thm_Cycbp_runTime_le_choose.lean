import Definitions.Def_Cycbp_Basic
import Mathlib.Combinatorics.SimpleGraph.Finite

namespace Cycbp

universe u

theorem runTime_le_choose {V : Type u} [Fintype V] (k : ℕ) (H : SimpleGraph V) :
    runTime k H ≤ (Fintype.card V).choose 2 := by sorry

end Cycbp
