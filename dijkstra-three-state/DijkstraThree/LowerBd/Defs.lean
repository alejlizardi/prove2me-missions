import DijkstraThree.Word.Basic
import Mathlib.Logic.Relation

/-!
# Explicit executions on words

Support for PROOF.md, Section 2. Words are written as blocks of equal entries. In every phase the
`L` that wait at the right end stay packed there; this is what makes "gap 0" possible in Phase 3.
-/

namespace DijkstraThree

/-- `k` holes. -/
abbrev Os (k : ℕ) : List Sym := List.replicate k .O

/-- `k` letters `L`. -/
abbrev Ls (k : ℕ) : List Sym := List.replicate k .L

/-- `k` letters `R`. -/
abbrev Rs (k : ℕ) : List Sym := List.replicate k .R

/-- Legitimacy read off the word, as in `legit_iff_word`: at most one letter, or two letters and
the word ends in `RL` or in `R`. -/
def LegitW (w : List Sym) : Prop :=
  letters w ≤ 1 ∨ (letters w = 2 ∧ ∃ u : List Sym, w = u ++ [.R, .L] ∨ w = u ++ [.R])

/-- `Exec W w w'`: the word `w` becomes `w'` by finitely many events of total weight `W`, each made
from a word that is not legitimate. The last word `w'` may be legitimate. -/
inductive Exec : ℤ → List Sym → List Sym → Prop
  | refl (w : List Sym) : Exec 0 w w
  | step {e : Event} {V W : ℤ} {w w' w'' : List Sym} (hw : ¬ LegitW w) (h : WStepE e V w w')
      (h' : Exec W w' w'') : Exec (V + W) w w''

/-- `Slide w w'`: `w` becomes `w'` by finitely many events `move`. Legitimacy is not looked at. -/
def Slide : List Sym → List Sym → Prop :=
  Relation.ReflTransGen fun w w' => WStepE .move 0 w w'

end DijkstraThree
