import FMS1.Defs.MaxRunningTime
import FMS1.Cycbp.Basic
import FMS1.Support.StepBridge
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Support `sup.max_bridge`: `M_{C_k}(n)` equals `Cycbp.maxRunTime k n`

Via `sup.step_bridge` (`hStep (cycleGraph k) = Cycbp.step k`), the processes, the running times,
and the maxima over graphs on `Fin n` agree (`Finset.sup'` versus `Finset.sup` on `ℕ`).
-/

namespace FMS1

open SimpleGraph

theorem hProcess_cycleGraph_eq_proc {V : Type*} [Fintype V] (k : ℕ) (hk : 3 ≤ k)
    (G : SimpleGraph V) (i : ℕ) : hProcess (cycleGraph k) G i = Cycbp.proc k G i := by
  have h : (hStep (cycleGraph k) : SimpleGraph V → SimpleGraph V) = Cycbp.step k :=
    funext fun G => hStep_cycleGraph_eq_step k hk G
  unfold hProcess Cycbp.proc
  rw [h]

theorem runningTime_cycleGraph_eq_runTime {V : Type*} [Fintype V] (k : ℕ) (hk : 3 ≤ k)
    (G : SimpleGraph V) : runningTime (cycleGraph k) G = Cycbp.runTime k G := by
  unfold runningTime Cycbp.runTime
  simp only [hProcess_cycleGraph_eq_proc k hk]

/-- For `k ≥ 3` and every `n`, `maxRunningTime (cycleGraph k) n = Cycbp.maxRunTime k n`. -/
theorem maxRunningTime_cycleGraph_eq_maxRunTime (k : ℕ) (hk : 3 ≤ k) (n : ℕ) :
    maxRunningTime (cycleGraph k) n = Cycbp.maxRunTime k n := by
  unfold maxRunningTime Cycbp.maxRunTime
  rw [Finset.sup'_eq_sup]
  simp only [runningTime_cycleGraph_eq_runTime k hk]

end FMS1
