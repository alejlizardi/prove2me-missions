import Definitions.Def_RhoMin_Defs
import Definitions.Def_RhoMin_Dir
import Definitions.Def_RhoMin_Piece
import Definitions.Def_RhoMin_Orient
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.FinRange
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Count
open RhoMin
variable {n : ℕ}

theorem RhoMin.alt_to_arc (σ : Equiv.Perm (Fin n)) (f : ℕ → ℕ) (hf : ∀ i : Fin n, (σ i).val = f i.val)
    (hpar : ∀ u, f u % 2 = u % 2) :
    ∀ (l : List (Fin n)) (x : Fin n) (c : Bool), Alt σ c (x :: l) →
      (c = decide (x.val % 2 = 1) → Walk (Arc f) ((x :: l).map Fin.val)) ∧
      (c = !decide (x.val % 2 = 1) → Walk (fun u v => Arc f v u) ((x :: l).map Fin.val)) := by sorry
