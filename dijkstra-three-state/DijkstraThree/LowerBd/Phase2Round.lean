import DijkstraThree.LowerBd.FrontBC
import Mathlib.Data.Int.ModEq

namespace DijkstraThree

theorem bal_Os (k : ℕ) : bal (List.replicate k .O) = 0 := by simp [bal, Sym.sgn]
theorem bal_Ls (k : ℕ) : bal (List.replicate k .L) = k := by simp [bal, Sym.sgn]
theorem bal_Rs (k : ℕ) : bal (List.replicate k .R) = -k := by simp [bal, Sym.sgn]

/-- Phase 2, one round, written with `N = p + 3m + c + 4`. The source's round `j` has `p = 2j`,
`m + 1 = a - j`, `c = b' + j`. The hypothesis `hs` is `s = 0`, needed for `E`. -/
theorem low_phase2_round (p m c : ℕ) (hc : 1 ≤ m + c) (hs : (c : ℤ) ≡ 2 * m + 1 [ZMOD 3]) :
    Exec (14 - 2 * ((p : ℤ) + 3 * m + c + 4) + 6 * p)
      ([.L] ++ Os p ++ Rs (2 * m + 2) ++ Os (m + 1) ++ Ls c)
      ([.L] ++ Os (p + 2) ++ Rs (2 * m) ++ Os m ++ Ls (c + 1)) := by
  have hd := hs.dvd
  have h1 := (low_slide_exec
    (low_slide_L ([.L] ++ Os p ++ Rs (2 * m + 2) ++ Os m) [] 1 c)).1 (by wlet)
  have h2 := Exec.one (not_legitW_three (by wlet))
    (WStepE.E ([.L] ++ Os p ++ Rs (2 * m + 2) ++ Os m ++ Ls c) (by
      simp only [sMod, bal_append, bal_cons, bal_nil, bal_Os, bal_Ls, bal_Rs, Sym.sgn]
      push_cast; omega))
  have h3 := low_front_bc p (2 * m + 1) (Os m ++ Ls (c + 1)) (by wlet)
  have h4 := low_front_bc (p + 1) (2 * m) (Os m ++ Ls (c + 1)) (by wlet)
  refine (low_exec_trans (low_exec_trans (low_exec_trans h1 (h2.cast rfl (by weq) rfl))
    (h3.cast rfl (by weq) rfl)) (h4.cast rfl (by weq) rfl)).cast ?_ (by weq) (by weq)
  simp only [List.length_append, List.length_replicate]; push_cast; ring

end DijkstraThree
