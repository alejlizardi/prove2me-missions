import DijkstraThree.LowerBd.ExecTrans
import DijkstraThree.LowerBd.SlideExec
import DijkstraThree.LowerBd.SlideL
import DijkstraThree.LowerBd.SlideR

namespace DijkstraThree

/-- Phase 2, half of item (2): `B` at the first letter, the new `R` moves next to the block of `R`,
`C` on the first two `R`, and the new `L` moves to position 1. -/
theorem low_front_bc (p q : ℕ) (v : List Sym) (hv : 2 ≤ q + letters v) :
    Exec (2 * ((p : ℤ) + q + 1 + v.length) + 1 - 3 * ((q : ℤ) + v.length))
      ([.L] ++ Os p ++ Rs (q + 1) ++ v)
      ([.L] ++ Os (p + 1) ++ Rs q ++ v) := by
  have h1 := Exec.one (not_legitW_three (by wlet)) (WStepE.B (Os p ++ Rs (q + 1) ++ v))
  have h2 := (low_slide_exec (low_slide_R [] (Rs (q + 1) ++ v) 1 p)).1 (by wlet)
  have h3 := Exec.one (not_legitW_three (by wlet)) (WStepE.C (Os p) (Rs q ++ v))
  have h4 := (low_slide_exec (low_slide_L [] (Rs q ++ v) (p + 1) 1)).1 (by wlet)
  refine (low_exec_trans (low_exec_trans (low_exec_trans h1 (h2.cast rfl (by weq) rfl))
    (h3.cast rfl (by weq) rfl)) (h4.cast rfl (by weq) rfl)).cast ?_ (by weq) (by weq)
  simp only [List.length_append, List.length_replicate]; push_cast; ring

end DijkstraThree
