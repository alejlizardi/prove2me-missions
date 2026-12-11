import Definitions.Def_Cycbp_LemmaC

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem lemmaC {k : ℕ} (hk5 : 5 ≤ k) (hodd : Odd k) :
    proc k (lollipop k) (k + 1) = ⊤ ∧ (k + 1) / 2 ≤ runTime k (lollipop k) := by sorry

end Cycbp
