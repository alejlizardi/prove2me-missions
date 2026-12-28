import DijkstraThree.LowerBd.Defs
import Mathlib.Tactic.Ring

namespace DijkstraThree

/-- Executions can be put one after the other; the weights add. -/
theorem low_exec_trans {V W : ℤ} {w w' w'' : List Sym} (h : Exec V w w') (h' : Exec W w' w'') :
    Exec (V + W) w w'' := by
  induction h with
  | refl w => simpa using h'
  | step hw hs _ ih => rw [add_assoc]; exact .step hw hs (ih h')

end DijkstraThree
