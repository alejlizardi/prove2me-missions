import Definitions.Def_RhoMin_Dir
import Definitions.Def_RhoMin_Piece
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Count
open RhoMin
variable {A : ℕ → ℕ → Prop}
variable {C : ChainData}

theorem RhoMin.endp (hC : IsChain A C) {j : ℕ} (hj : j < C.K) {L : ℕ}
    (hL : BoundL A (C.I j) (C.c j) (C.w j) L) {Q : List ℕ} (hnd : Q.Nodup) (hw : Walk A Q)
    (hX : ∀ x ∈ Q, x ∈ C.X)
    (hnot : ¬ ((∃ x ∈ Q.head?, x ∈ C.I j) ∧ (∃ y ∈ Q.getLast?, y ∈ C.I j))) :
    cnt (C.I j) Q ≤ L + 1 ∧ cnt (C.M j) Q ≤ L + 3 := by sorry
