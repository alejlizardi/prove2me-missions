import Definitions.Def_RhoMin_Dir
import Definitions.Def_RhoMin_Piece
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Count
open RhoMin
variable {A : ℕ → ℕ → Prop} {C : ChainData}

theorem RhoMin.chainR (hC : IsChain A C) {R L Mm : ℕ} (hR : ∀ j < C.K, BoundR A (C.I j) R)
    (hL : ∀ j < C.K, BoundL A (C.I j) (C.c j) (C.w j) L)
    (hM : ∀ j < C.K, BoundM A (C.I j) (C.c j) (C.w j) Mm) :
    BoundR A C.X (max (max R (Mm + 1)) (2 * C.K + 2 * L + 5)) := by sorry
