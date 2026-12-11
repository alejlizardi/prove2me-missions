import Definitions.Def_Cycbp_PathFn
import Mathlib.Data.List.GetD

namespace Cycbp

universe u

theorem finset_enum {V : Type u} (A : Finset V) (d : V) : ∃ α : ℕ → V,
    (∀ i, i < A.card → α i ∈ A) ∧ ∀ i j, i < A.card → j < A.card → α i = α j → i = j := by sorry

end Cycbp
