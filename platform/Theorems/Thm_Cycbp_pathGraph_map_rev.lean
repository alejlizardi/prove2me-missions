import Definitions.Def_Cycbp_PathRound
import Mathlib.Tactic.LinearCombination

namespace Cycbp

open SimpleGraph

theorem pathGraph_map_rev (n : ℕ) :
    (pathGraph n).map (Fin.revPerm (n := n)).toEmbedding = pathGraph n := by sorry

end Cycbp
