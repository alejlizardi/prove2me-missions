import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Count

namespace RhoMin

variable {V : Type*} [DecidableEq V]

set_option linter.unusedSectionVars false

def Walk (A : V → V → Prop) : List V → Prop
  | [] => True
  | [_] => True
  | x :: y :: l => A x y ∧ Walk A (y :: l)

def IsEnd (x : V) (l : List V) : Prop := l.head? = some x ∨ l.getLast? = some x

def cnt (S : Finset V) (l : List V) : ℕ := l.countP (fun x => decide (x ∈ S))
end RhoMin
