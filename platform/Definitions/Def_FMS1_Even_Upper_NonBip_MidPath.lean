import Definitions.Def_Cycbp_ChordBase
import Definitions.Def_FMS1_Even_Upper_NonBip_Fold

/-!
# Proof of `evn.midpath`: Claim 6.9, the odd path of `G_1` (with the repair of l.1005)

The path is described by two index sequences: `A` (indices `j` of `v_j = u (c - j)`, from `v_0` to `v_ℓ`)
and `B` (indices of `w_j = u (c + 1 + j)`, from `w_0` to `w_{ℓ'}`), each written in digits base `b = k - 1`
(`A i = b * DA i + RA i`), so that every case condition is linear arithmetic.
-/

namespace Cycbp

universe u

namespace MidPathAux

variable {V : Type u} {G : SimpleGraph V}

/-- Walk position of the `i`-th vertex: first `v_{A (n-1)}, …, v_{A 0}`, then `w_{B 0}, …`. -/
def armPos (n c : ℕ) (A B : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i < n then c - A (n - 1 - i) else c + 1 + B (i - n)

/-- Admissible digit steps `(D, R) → (D', R')` (values `b D + R`): `+1`, `-1`, `+b`, `+1` with carry,
`-1` with borrow. -/
def Step (b D R D' R' : ℕ) : Prop :=
  (D' = D ∧ R' = R + 1) ∨ (D' = D ∧ R = R' + 1) ∨ (D' = D + 1 ∧ R' = R) ∨
  (D' = D + 1 ∧ R' = 0 ∧ R + 1 = b) ∨ (D = D' + 1 ∧ R = 0 ∧ R' + 1 = b)

end MidPathAux

end Cycbp
