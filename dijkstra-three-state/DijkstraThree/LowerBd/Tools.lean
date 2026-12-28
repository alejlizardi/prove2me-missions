import DijkstraThree.LowerBd.Defs
import DijkstraThree.Word.Legit
import DijkstraThree.Word.PosWeight

/-!
# Small tools for the explicit executions
-/

namespace DijkstraThree

theorem rep_comm (a : Sym) (k : ℕ) (v : List Sym) :
    List.replicate k a ++ a :: v = a :: (List.replicate k a ++ v) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [List.replicate_succ, List.cons_append, ih]

theorem letters_Os (k : ℕ) : letters (List.replicate k .O) = 0 := by
  simp [letters, List.count_replicate]

theorem letters_Ls (k : ℕ) : letters (List.replicate k .L) = k := by
  simp [letters, List.count_replicate]

theorem letters_Rs (k : ℕ) : letters (List.replicate k .R) = k := by
  simp [letters, List.count_replicate]

/-- Equality of two words written as blocks. -/
macro "weq" : tactic =>
  `(tactic| simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil,
      List.replicate_succ, List.replicate_zero, rep_comm, Nat.add_zero, Nat.zero_add])

/-- Lower bounds for the number of letters of a word written as blocks. -/
macro "wlet" : tactic =>
  `(tactic| (simp only [letters_append, letters_L, letters_R, letters_O, letters_nil, letters_Os,
      letters_Ls, letters_Rs]; omega))

theorem not_legitW_three {w : List Sym} (h : 3 ≤ letters w) : ¬ LegitW w := by
  rintro (h' | ⟨h', -⟩) <;> omega

theorem not_legitW_noR {w : List Sym} (h : 2 ≤ letters w) (hR : Sym.R ∉ w) : ¬ LegitW w := by
  rintro (h' | ⟨-, u, rfl | rfl⟩)
  · omega
  · simp at hR
  · simp at hR

theorem not_legitW_O {w : List Sym} (h : 2 ≤ letters w) : ¬ LegitW (w ++ [.O]) := by
  rintro (h' | ⟨-, u, h' | h'⟩)
  · rw [letters_append] at h'; omega
  · have := congrArg List.getLast? h'; simp at this
  · have := congrArg List.getLast? h'; simp at this

theorem Exec.one {e : Event} {V : ℤ} {w w' : List Sym} (hw : ¬ LegitW w)
    (h : WStepE e V w w') : Exec V w w' := by
  simpa using Exec.step hw h (Exec.refl w')

/-- Change the way the weight and the words are written. -/
theorem Exec.cast {V W : ℤ} {w w' u u' : List Sym} (h : Exec V w w') (hV : V = W) (hw : w = u)
    (hw' : w' = u') : Exec W u u' := by
  subst hV hw hw'; exact h

theorem Slide.rfl' (w : List Sym) : Slide w w := Relation.ReflTransGen.refl

theorem Slide.one {w w' : List Sym} (h : WStepE .move 0 w w') : Slide w w' :=
  Relation.ReflTransGen.single h

theorem Slide.trans' {w w' w'' : List Sym} (h : Slide w w') (h' : Slide w' w'') : Slide w w'' :=
  Relation.ReflTransGen.trans h h'

theorem Slide.cast {w w' u u' : List Sym} (h : Slide w w') (hw : w = u) (hw' : w' = u') :
    Slide u u' := by
  subst hw hw'; exact h

end DijkstraThree
