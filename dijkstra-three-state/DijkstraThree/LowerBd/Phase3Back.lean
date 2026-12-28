import DijkstraThree.LowerBd.ExecTrans
import DijkstraThree.LowerBd.SlideExec
import DijkstraThree.LowerBd.SlideL
import DijkstraThree.LowerBd.SlideR

namespace DijkstraThree

/-- Phase 3, item 5, for `k = t + 6` and `N = h + t + 6`. -/
theorem low_phase3_back (h t : ℕ) :
    Exec (3 * ((h : ℤ) + t + 6) + 6 - 3 * ((t : ℤ) + 6))
      ([.R] ++ Os (h + 1) ++ Ls (t + 4))
      ([.L] ++ Os (h + 3) ++ Ls (t + 2)) := by
  have h1 := (low_slide_exec (low_slide_L [.R] (Ls (t + 2)) (h + 1) 2)).1 (by wlet)
  have h2 := Exec.one (not_legitW_three (by wlet)) (WStepE.A [.R] (Os (h + 1) ++ Ls (t + 2)))
  have h3 := (low_slide_exec (low_slide_R [] (Ls (t + 2)) 2 (h + 2))).1 (by wlet)
  have h4 := Exec.one (not_legitW_three (by wlet)) (WStepE.C (Os (h + 2)) (Ls (t + 2)))
  have h5 := (low_slide_exec (low_slide_L [] (Ls (t + 2)) (h + 3) 1)).1 (by wlet)
  have a1 := low_exec_trans h1 (h2.cast rfl (by weq) rfl)
  have a2 := low_exec_trans a1 (h3.cast rfl (by weq) rfl)
  have a3 := low_exec_trans a2 (h4.cast rfl (by weq) rfl)
  refine (low_exec_trans a3 (h5.cast rfl (by weq) rfl)).cast ?_ (by weq) (by weq)
  simp only [List.length_append, List.length_replicate]; push_cast; ring

end DijkstraThree
