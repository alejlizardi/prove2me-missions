import Definitions.Def_FMS1_MaxRunningTime
import Definitions.Def_Cycbp_Extract
import Definitions.Def_Cycbp_Far
import Definitions.Def_Cycbp_LemmaC
import Definitions.Def_FMS1_StepBridge
import Theorems.Thm_FMS1_maxRunningTime_cycleGraph_eq_maxRunTime
import Theorems.Thm_Cycbp_runTime_three_le
import Theorems.Thm_Cycbp_clog_le_runTime_three_pathGraph
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.Floor.Ring

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem runTime_le_maxRunTime (k : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) :
    runTime k G ≤ maxRunTime k n :=
  Finset.le_sup (f := fun G : SimpleGraph (Fin n) => runTime k G) (Finset.mem_univ G)

/-- The two halves of a formula for M_{C_k}(n). -/
theorem maxRunTime_eq_iff {k n m : ℕ} :
    maxRunTime k n = m ↔
      (∀ G : SimpleGraph (Fin n), runTime k G ≤ m) ∧ ∃ G : SimpleGraph (Fin n), runTime k G = m := by
  constructor
  · rintro rfl
    refine ⟨runTime_le_maxRunTime k, ?_⟩
    obtain ⟨G, -, hG⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (SimpleGraph (Fin n)))
      Finset.univ_nonempty (fun G : SimpleGraph (Fin n) => runTime k G)
    exact ⟨G, hG.symm⟩
  · rintro ⟨hle, G, hG⟩
    exact le_antisymm (Finset.sup_le fun G _ => hle G) (hG ▸ runTime_le_maxRunTime k G)

end Cycbp

namespace FMS1

open SimpleGraph

theorem maxRunTime_three_eq (n : ℕ) : Cycbp.maxRunTime 3 n = Nat.clog 2 (n - 1) :=
  Cycbp.maxRunTime_eq_iff.mpr
    ⟨fun G => Cycbp.runTime_three_le n G,
      ⟨pathGraph n, le_antisymm (Cycbp.runTime_three_le n _)
        (Cycbp.clog_le_runTime_three_pathGraph n)⟩⟩

end FMS1

open FMS1
open SimpleGraph

/-- Theorem 1.2, `k = 3`: for large `n`, `M_{K_3}(n) = ⌈log₂(n + 9 − 12 + 2)⌉ = ⌈log₂(n − 1)⌉`. -/
theorem solution :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (maxRunningTime (cycleGraph 3) n : ℤ) =
        ⌈Real.logb (((3 : ℕ) : ℝ) - 1)
          ((n : ℝ) + ((3 : ℕ) : ℝ) ^ 2 - 4 * ((3 : ℕ) : ℝ) + 2)⌉ := by
  refine ⟨2, fun n hn => ?_⟩
  rw [maxRunningTime_cycleGraph_eq_maxRunTime 3 le_rfl n, maxRunTime_three_eq]
  have hb : (((3 : ℕ) : ℝ) - 1) = ((2 : ℕ) : ℝ) := by norm_num
  have hx : ((n : ℝ) + ((3 : ℕ) : ℝ) ^ 2 - 4 * ((3 : ℕ) : ℝ) + 2) = ((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [hb, hx, ← Real.natCeil_logb_natCast]
  rw [Int.natCast_ceil_eq_ceil]
  apply Real.logb_nonneg (by norm_num)
  have : (1 : ℕ) ≤ n - 1 := by omega
  exact_mod_cast this
