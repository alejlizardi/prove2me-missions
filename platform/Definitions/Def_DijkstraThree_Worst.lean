import Definitions.Def_DijkstraThree_Run

namespace DijkstraThree

/-- `T` is the worst-case number of steps for the ring of `n` machines, the source's `T(n)`: every
run, from any configuration, has at most `T` steps, and some run has exactly `T` steps. The source
assumes `n ≥ 3`; this is not part of the definition. -/
def IsWorstCase (n T : ℕ) : Prop :=
  (∀ (k : ℕ) (x : ℕ → Config n), IsRun k x → k ≤ T) ∧
    ∃ x : ℕ → Config n, IsRun T x

end DijkstraThree
