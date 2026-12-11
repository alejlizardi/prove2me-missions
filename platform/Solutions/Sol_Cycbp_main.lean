import Definitions.Def_Cycbp_Extract
import Definitions.Def_Cycbp_Far
import Definitions.Def_Cycbp_LemmaC
import Theorems.Thm_Cycbp_upper
import Theorems.Thm_Cycbp_maxRunTime_ge

open Cycbp

/-- **The headline theorem.** For every odd `k ≥ 5` and every `n ≥ k`,
`M_{C_k}(n) = max((k+1)/2, ⌈log_{k−1}(n + k² − 4k + 2)⌉)`. No hypotheses beyond these. -/
theorem solution (k n : ℕ) (hodd : Odd k) (hk : 5 ≤ k) (hkn : k ≤ n) :
    maxRunTime k n = max ((k + 1) / 2) (r n k) := by
  have hko : k % 2 = 1 := Nat.odd_iff.mp hodd
  apply le_antisymm
  · exact Finset.sup_le fun G _ => upper hk hko G
  · exact maxRunTime_ge hk hodd hkn
