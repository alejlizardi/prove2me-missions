import Definitions.Def_RhoMin_Orient
import Definitions.Def_RhoMin_Defs
import Definitions.Def_RhoMin_Piece
import Definitions.Def_RhoMin_Dir
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.FinRange
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Count
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace RhoMin

structure Pieces where
  p : ℕ
  K : ℕ
  r : ℕ → ℕ
  g : ℕ → ℕ → ℕ
  eps : Bool

/-- The values of the gadget Y(g) of size r + 3 (positions 0, 1, 2..r+1, r+2). -/
def gadV (r : ℕ) (g : ℕ → ℕ) (k : ℕ) : ℕ :=
  if k = 0 then 0 else if k = 1 then r + 2 else if k ≤ r + 1 then g (k - 2) + 2 else 1

namespace Pieces

def offs (P : Pieces) (j : ℕ) : ℕ := P.p + ∑ i ∈ Finset.range j, (P.r i + 3)

def toData (P : Pieces) : ChainData where
  K := P.K
  z := P.offs
  a j := P.offs j + 1
  b j := P.offs j + P.r j + 2
  c j := P.offs j + 2
  w j := P.offs j + P.r j + 1
  I j := Finset.Ico (P.offs j + 2) (P.offs j + 2 + P.r j)
  X := Finset.Ico P.p (P.offs P.K + if P.eps then 1 else 0)

end Pieces

structure Fits (f : ℕ → ℕ) (P : Pieces) : Prop where
  peven : P.p % 2 = 0
  rodd : ∀ j < P.K, P.r j % 2 = 1
  gin : ∀ j < P.K, ∀ i < P.r j, P.g j i < P.r j
  ginj : ∀ j < P.K, ∀ i < P.r j, ∀ i' < P.r j, P.g j i = P.g j i' → i = i'
  g0 : ∀ j < P.K, P.g j 0 = 0
  glast : ∀ j < P.K, P.g j (P.r j - 1) = P.r j - 1
  hf : ∀ j < P.K, ∀ k < P.r j + 3, f (P.offs j + k) = P.offs j + gadV (P.r j) (P.g j) k
  heps : P.eps = true → f (P.offs P.K) = P.offs P.K
end RhoMin
