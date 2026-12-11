import Definitions.Def_Cycbp_ChordBase

namespace Cycbp

open SimpleGraph

universe u

variable {k : ℕ}

theorem cycle_path_ends (hk3 : 3 ≤ k) {f : ℕ → Fin k} {a b : Fin k}
    (hf : IsPathFn (Jg k 1) k f a b) : (Jg k 1).Adj a b := by sorry

end Cycbp
