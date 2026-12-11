import Definitions.Def_Cycbp_Basic
import Mathlib.NumberTheory.FrobeniusNumber

namespace Cycbp

/-- `X ∈ Σ = {α(k−2) + βk : α, β ∈ ℕ}` (as an integer; negative integers are never in Σ). -/
def InSig (k : ℕ) (X : ℤ) : Prop := ∃ α β : ℕ, X = (α : ℤ) * ((k : ℤ) - 2) + (β : ℤ) * k

end Cycbp
