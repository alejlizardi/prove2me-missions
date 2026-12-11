import Definitions.Def_Cycbp_LemmaC

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem lol_slow_pair {k : ℕ} (hk : 5 ≤ k) (hodd : k % 2 = 1) :
    ∀ j, j ≤ (k - 1) / 2 →
      ¬ (proc k (lollipop k) j).Adj ⟨(k + 1) / 2 - 1, by omega⟩ ⟨(k + 1) / 2 + 1, by omega⟩ := by sorry

end Cycbp
