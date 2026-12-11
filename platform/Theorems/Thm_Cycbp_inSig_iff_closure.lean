import Definitions.Def_Cycbp_Sylvester
import Mathlib.NumberTheory.FrobeniusNumber

namespace Cycbp

theorem inSig_iff_closure {k : ℕ} (hk : 5 ≤ k) (X : ℕ) :
    InSig k X ↔ X ∈ AddSubmonoid.closure ({k - 2, k} : Set ℕ) := by sorry

end Cycbp
