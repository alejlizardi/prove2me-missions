import Definitions.Def_Cycbp_LemmaC

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem lol_percolates {k : ℕ} (hk5 : 5 ≤ k) : proc k (lollipop k) (k + 1) = ⊤ := by sorry

end Cycbp
