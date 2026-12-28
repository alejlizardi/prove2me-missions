import DijkstraThree.LowerBd.ExecTrans
import DijkstraThree.LowerBd.SlideExec
import DijkstraThree.LowerBd.SlideL

namespace DijkstraThree

/-- Phase 1, one item: the next two `L` move left to the block of `R`, then `A`. -/
theorem low_phase1_step (p i r : ℕ) :
    Exec (3 * ((i : ℤ) + r + 1))
      ([.L] ++ Rs p ++ Os i ++ Ls (r + 2))
      ([.L] ++ Rs (p + 1) ++ Os (i + 1) ++ Ls r) := by
  have h1 := (low_slide_exec (low_slide_L ([.L] ++ Rs p) (Ls r) i 2)).1 (by wlet)
  have h2 := Exec.one (not_legitW_three (by wlet)) (WStepE.A ([.L] ++ Rs p) (Os i ++ Ls r))
  refine (low_exec_trans h1 (h2.cast rfl (by weq) rfl)).cast ?_ (by weq) (by weq)
  simp only [List.length_append, List.length_replicate]; push_cast; ring

end DijkstraThree
