import Definitions.Def_Cycbp_PathRound
import Theorems.Thm_Cycbp_signed_diff
import Theorems.Thm_Cycbp_PP_of_inSig

open Cycbp
open SimpleGraph

/-- **Theorem "paths, every round".** For odd `k ≥ 5`, `n ≥ 2b`, `i ≥ 2` and `x < y`: `xy` is an edge
of `P_n^i` iff `b^i − (y − x) ∈ Σ`. -/
theorem solution {k n : ℕ} (hk5 : 5 ≤ k) (hodd : k % 2 = 1) (hn : 2 * (k - 1) ≤ n)
    {i : ℕ} (hi : 2 ≤ i) {x y : Fin n} (hxy : x.val < y.val) :
    (PP k n i).Adj x y ↔ InSig k (((k : ℤ) - 1) ^ i - ((y.val : ℤ) - x.val)) :=
  ⟨signed_diff hk5 i (by omega) x y, PP_of_inSig hk5 hodd hn hi hxy⟩
