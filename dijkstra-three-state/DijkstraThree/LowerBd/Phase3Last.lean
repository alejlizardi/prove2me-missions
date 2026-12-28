import DijkstraThree.LowerBd.Phase2Round

namespace DijkstraThree

/-- Phase 3, item 6 (`k = 3`), with `N = h + 3`. All words before the last are illegitimate, also
those with two letters. -/
theorem low_phase3_last (h : ℕ) :
    Exec (3 * ((h : ℤ) + 3) - 5)
      ([.R] ++ Os (h + 1) ++ [.L])
      (Os h ++ [.R, .O, .R]) := by
  have h1 := Exec.one (w := [.R] ++ Os h ++ .O :: .L :: []) (by
      rintro (h' | ⟨-, u, h' | h'⟩)
      · revert h'
        simp only [letters_append, letters_L, letters_R, letters_O, letters_nil, letters_Os]
        omega
      · have := (List.append_inj' h' rfl).2; simp at this
      · have h'' : ([.R] ++ Os h ++ [.O]) ++ [Sym.L] = u ++ [.R] := by rw [← h']; weq
        have := (List.append_inj' h'' rfl).2; simp at this) (WStepE.moveL ([.R] ++ Os h) [])
  have h2 := Exec.one (not_legitW_O (by wlet)) (WStepE.E ([.R] ++ Os h ++ [.L]) (by
      simp only [sMod, bal_append, bal_cons, bal_nil, bal_Os, Sym.sgn]
      omega))
  have h3 := (low_slide_exec (low_slide_L [.R] [] h 2)).1 (by wlet)
  have h4 := Exec.one (not_legitW_three (by wlet)) (WStepE.A [.R] (Os h))
  have h5 := (low_slide_exec (low_slide_R [] [] 2 h)).2.2 (by wlet)
  have h6 := Exec.one (w := Os h ++ [.R] ++ .R :: .O :: [])
    (by
      rw [show Os h ++ [.R] ++ .R :: .O :: [] = (Os h ++ [.R] ++ [.R]) ++ [.O] by weq]
      exact not_legitW_O (by wlet))
    (WStepE.moveR (Os h ++ [.R]) [])
  have a1 := low_exec_trans h1 (h2.cast rfl (by weq) rfl)
  have a2 := low_exec_trans a1 (h3.cast rfl (by weq) rfl)
  have a3 := low_exec_trans a2 (h4.cast rfl (by weq) rfl)
  have a4 := low_exec_trans a3 (h5.cast rfl (by weq) rfl)
  refine (low_exec_trans a4 (h6.cast rfl (by weq) rfl)).cast ?_ (by weq) (by weq)
  simp only [List.length_replicate]; ring

end DijkstraThree
