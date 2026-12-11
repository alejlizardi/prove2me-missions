import Definitions.Def_RhoMin_Dir
import Definitions.Def_RhoMin_Piece
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Count
open RhoMin
variable {A : ℕ → ℕ → Prop} {C : ChainData}

theorem RhoMin.chainL (hC : IsChain A C) {L : ℕ} (hL : ∀ j < C.K, BoundL A (C.I j) (C.c j) (C.w j) L) :
    BoundL A C.X (C.z 0) (C.z C.K) (2 * C.K + L + 3) := by sorry
