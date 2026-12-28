import DijkstraThree.LowerBd.Phase2Round

namespace DijkstraThree

/-- Phase 3, items 1-4, for `k = r + 3` letters `L` and `N = h + r + 3`; `r = 0` is allowed. All `L`
but the first are packed at the right end. -/
theorem low_phase3_front (h r : ℕ) (hr : 3 ∣ r) :
    Exec (7 * ((h : ℤ) + r + 3) - 1 - 3 * ((r : ℤ) + 3))
      ([.L] ++ Os h ++ Ls (r + 2))
      ([.R] ++ Os (h + 1) ++ Ls (r + 1)) := by
  have h1 := (low_slide_exec (low_slide_L [.L] (Ls r) h 2)).1 (by wlet)
  have h2 := Exec.one (not_legitW_three (by wlet)) (WStepE.A [.L] (Os h ++ Ls r))
  have h3 : Exec 0 ([.L, .R] ++ Os h ++ Os 1 ++ Ls r) ([.L, .R] ++ Os h ++ Ls r ++ Os 1) := by
    rcases Nat.eq_zero_or_pos r with rfl | h0
    · exact (Exec.refl _).cast rfl rfl (by weq)
    · exact ((low_slide_exec (low_slide_L ([.L, .R] ++ Os h) [] 1 r)).1 (by wlet)).cast rfl
        (by weq) (by weq)
  have h4 := Exec.one (not_legitW_O (by wlet)) (WStepE.E ([.L, .R] ++ Os h ++ Ls r) (by
      simp only [sMod, bal_append, bal_cons, bal_nil, bal_Os, bal_Ls, Sym.sgn]
      omega))
  have h5 := Exec.one (not_legitW_three (by wlet)) (WStepE.B ([.R] ++ Os h ++ Ls (r + 1)))
  have h6 := (low_slide_exec (low_slide_R [] (Ls (r + 1)) 2 h)).1 (by wlet)
  have h7 := Exec.one (not_legitW_three (by wlet)) (WStepE.C (Os h) (Ls (r + 1)))
  have h8 := (low_slide_exec (low_slide_L [] (Ls (r + 1)) (h + 1) 1)).2.1 (by wlet) (by simp)
  have h9 := Exec.one (not_legitW_noR (by wlet) (by simp)) (WStepE.B (Os (h + 1) ++ Ls (r + 1)))
  have a1 := low_exec_trans h1 (h2.cast rfl (by weq) rfl)
  have a2 := low_exec_trans a1 (h3.cast rfl (by weq) rfl)
  have a3 := low_exec_trans a2 (h4.cast rfl (by weq) rfl)
  have a4 := low_exec_trans a3 (h5.cast rfl (by weq) rfl)
  have a5 := low_exec_trans a4 (h6.cast rfl (by weq) rfl)
  have a6 := low_exec_trans a5 (h7.cast rfl (by weq) rfl)
  have a7 := low_exec_trans a6 (h8.cast rfl (by weq) rfl)
  refine (low_exec_trans a7 (h9.cast rfl (by weq) rfl)).cast ?_ (by weq) (by weq)
  simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
  push_cast; ring

end DijkstraThree
