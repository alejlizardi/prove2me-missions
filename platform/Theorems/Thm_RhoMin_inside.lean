import Definitions.Def_RhoMin_Dir
import Definitions.Def_RhoMin_Piece
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Count
open RhoMin
variable {A : ℕ → ℕ → Prop}
variable {C : ChainData}

theorem RhoMin.inside (hC : IsChain A C) {j : ℕ} (hj : j < C.K) {R Mm : ℕ}
    (hR : BoundR A (C.I j) R) (hM : BoundM A (C.I j) (C.c j) (C.w j) Mm)
    {Q : List ℕ} (hnd : Q.Nodup) (hw : Walk A Q) (hX : ∀ x ∈ Q, x ∈ C.X)
    (hh : ∀ x ∈ Q.head?, x ∈ C.I j) (hl : ∀ x ∈ Q.getLast?, x ∈ C.I j) :
    Q.length ≤ max R (Mm + 1) := by sorry
