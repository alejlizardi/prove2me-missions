import Definitions.Def_RhoMin_Dir
import Definitions.Def_RhoMin_Piece
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Count
open RhoMin
variable {A : ℕ → ℕ → Prop}
variable {C : ChainData}

theorem RhoMin.pass (hC : IsChain A C) {j : ℕ} (hj : j < C.K) {Q : List ℕ} (hnd : Q.Nodup) (hw : Walk A Q)
    (hX : ∀ x ∈ Q, x ∈ C.X) (hend : ∀ x, IsEnd x Q → x ∉ C.M j) :
    cnt (C.M j) Q ≤ 1 ∧ (cnt (C.M j) Q ≠ 0 → C.z j ∈ Q ∧ C.z (j + 1) ∈ Q) := by sorry
