import Definitions.Def_Cycbp_PathFn
import Definitions.Def_Cycbp_Sylvester
import Mathlib.Tactic.LinearCombination

namespace Cycbp

open SimpleGraph

/-- `P_n^i`. -/
abbrev PP (k n i : ℕ) : SimpleGraph (Fin n) := proc k (pathGraph n) i

/-! ## Round 1 -/

/-! ## The signed-difference obstruction -/

/-! ## Reflection `v ↦ n − 1 − v` -/

/-! ## Round 2 -/

/-- `e ∈ S_2`: `e = s·b + t` with `0 ≤ s ≤ b`, `t ≡ s (mod 2)`, `|t| ≤ b − s`, `e ≥ 1` (b = k − 1),
written with `t = p − q`, `p + q = b − s` (so every quantity is a natural number). -/
def S2 (k e : ℕ) : Prop :=
  ∃ s p q : ℕ, p + q + s = k - 1 ∧ e + q = s * (k - 1) + p ∧ 1 ≤ e

/-! ## Facts about `S_2` -/

/-! ## Building blocks -/

/-! ## Corollary "running time of paths" -/

end Cycbp
