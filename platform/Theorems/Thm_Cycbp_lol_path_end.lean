import Definitions.Def_Cycbp_LemmaC

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem lol_path_end {k : ℕ} (hk : 5 ≤ k) {f : ℕ → Fin k} {x y : Fin k}
    (hf : IsPathFn (lollipop k) k f x y) :
    (x.val = k - 1 ∧ y.val ≤ 1) ∨ (y.val = k - 1 ∧ x.val ≤ 1) := by sorry

end Cycbp
