import DijkstraThree.Word.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace DijkstraThree

theorem bal_append (u w : List Sym) : bal (u ++ w) = bal u + bal w := by
  simp [bal]

theorem bal_cons (a : Sym) (w : List Sym) : bal (a :: w) = a.sgn + bal w := by
  simp [bal]

theorem bal_nil : bal [] = 0 := rfl

theorem wPos_append (u w : List Sym) :
    wPos (u ++ w) = wPos u + bal u * (w.length : ℤ) + wPos w := by
  induction u with
  | nil => simp [wPos, bal]
  | cons a u ih =>
    simp only [List.cons_append, wPos, ih, bal_cons, List.length_append]
    push_cast
    ring

/-- Lemma 2: in every step, `1 = (change of Pos) + weight`. -/
theorem pos_weight {e : Event} {W : ℤ} {w w' : List Sym} (h : WStepE e W w w') :
    1 = wPos w' - wPos w + W := by
  cases h <;> simp only [wPos_append, wPos, Sym.sgn, List.length_cons, List.length_nil] <;>
    push_cast <;> ring

end DijkstraThree
