import DijkstraThree.LowerBd.Phase1
import DijkstraThree.LowerBd.Phase2
import DijkstraThree.LowerBd.Phase3
import DijkstraThree.LowerBd.Pos
import DijkstraThree.LowerBd.Count
import DijkstraThree.LowerBd.ExecRun
import DijkstraThree.Word.Surj
import Mathlib.Tactic.Linarith

namespace DijkstraThree

/-- Section 2: every admissible `a` gives a run of exactly `F(n,a)` steps. -/
theorem low_run (n : ℕ) (hn : 9 ≤ n) (a : ℤ) (ha : a ∈ admissible n) :
    ∃ (k : ℕ) (X : ℕ → Config n), IsRun k X ∧ (k : ℚ) = F n a := by
  obtain ⟨h0, h1, h2⟩ := ha
  lift a to ℕ using h0
  have h2' := h2.dvd
  obtain ⟨c, rfl⟩ : ∃ c, n = 3 * a + c + 2 := ⟨n - 3 * a - 2, by omega⟩
  obtain ⟨K, hK⟩ : ∃ K, a + c = 3 * K + 2 := ⟨(a + c) / 3, by push_cast at h2'; omega⟩
  have p1 := low_phase1 a a 0 c
  have p2 := low_phase2 a 0 c (by omega) (by rw [Int.modEq_iff_dvd]; push_cast at h2' ⊢; omega)
  have p3 := low_phase3 K (2 * a)
  have e1 : [Sym.L] ++ Rs (a + a) ++ Os (0 + a) ++ Ls c
      = [.L] ++ Os 0 ++ Rs (2 * a) ++ Os a ++ Ls c := by simp [two_mul]
  have e2 : [Sym.L] ++ Os (0 + 2 * a) ++ Ls (c + a) = [.L] ++ Os (2 * a) ++ Ls (3 * K + 2) := by
    rw [show c + a = 3 * K + 2 by omega, zero_add]
  rw [e1] at p1
  rw [e2] at p2
  have E := low_exec_trans (low_exec_trans p1 p2) p3
  obtain ⟨x, hx⟩ := word_surj (n := 3 * a + c + 2) ([.L] ++ Rs a ++ Os 0 ++ Ls (2 * a + c))
    (by simp; omega)
  obtain ⟨k, X, hX, -, -, hk⟩ := low_exec_run (by omega) E x hx
  refine ⟨k, X, hX, ?_⟩
  have hp := low_pos a (2 * a + c) (2 * a + 3 * K)
  have e0 : [Sym.L] ++ Rs a ++ Os 0 ++ Ls (2 * a + c) = [.L] ++ Rs a ++ Ls (2 * a + c) := by simp
  rw [e0, hp.2] at hk
  rw [← low_count a c K hK (wPos ([.L] ++ Rs a ++ Ls (2 * a + c))) (by have := hp.1; push_cast at this; linarith)]
  have hK' : (a : ℤ) + c = 3 * K + 2 := by exact_mod_cast hK
  have hN : (2 * (a : ℤ) + 3 * K + 3) = 3 * a + c + 1 := by linarith
  have : (k : ℤ) = _ := hk
  rw [← Int.cast_natCast k, this]
  congr 1
  push_cast
  rw [hN]
  simp only [zero_add, add_zero]
  ring

end DijkstraThree
