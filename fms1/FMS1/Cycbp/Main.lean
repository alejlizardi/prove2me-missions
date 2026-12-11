/-
# The headline theorem (statement only)

For every odd k ≥ 5 and every n ≥ k,
    M_{C_k}(n) = max( (k+1)/2 , ⌈log_{k−1}(n + k² − 4k + 2)⌉ ).

Corpus source: Corollary R4.4 of `Cycle_Bootstrap_Trees/CT-STRUCT/FINDINGS.md` (ledger row
Q-CT-STRUCT.19 = NGT-D7), route (c), with the path upper bound replaced (2026-11-25) by the
proposition of `research/ck_running_time_paper/AUDIT_REPORT.md` §3 (P_n^i is complete iff
n ≤ (k−1)^i − F, for n ≥ 2k−2 and i ≥ 2). With that replacement no statement of Part I is assumed:
the target is this one theorem with `#print axioms` showing only Lean's standard axioms.

`(k+1)/2` is natural-number division; for odd `k` it is exact. `r n k` is ⌈log_{k−1}(n + F)⌉
(`r_eq_ceil_logb` in `LogForm.lean`).

Proof: upper bound `upper` (Upper.lean: Comp + Proposition "orderk" + Theorems "close pairs" and
"far pairs"), lower bound `maxRunTime_ge` (Lower.lean: Lemma C + paths).

Status: 0 `sorry`, 0 `axiom`.
-/
import FMS1.Cycbp.Upper
import FMS1.Cycbp.Lower

namespace Cycbp

/-- **The headline theorem.** For every odd `k ≥ 5` and every `n ≥ k`,
`M_{C_k}(n) = max((k+1)/2, ⌈log_{k−1}(n + k² − 4k + 2)⌉)`. No hypotheses beyond these. -/
theorem main (k n : ℕ) (hodd : Odd k) (hk : 5 ≤ k) (hkn : k ≤ n) :
    maxRunTime k n = max ((k + 1) / 2) (r n k) := by
  have hko : k % 2 = 1 := Nat.odd_iff.mp hodd
  apply le_antisymm
  · exact Finset.sup_le fun G _ => upper hk hko G
  · exact maxRunTime_ge hk hodd hkn

end Cycbp
