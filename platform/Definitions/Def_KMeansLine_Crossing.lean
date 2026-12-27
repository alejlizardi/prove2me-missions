import Definitions.Def_KMeansLine_Run

namespace KMeansLine

variable {n k : ℕ}

/-- The step `b → b'` is a down-crossing of the level `p` by the cut `i`: `b_i ≥ p > b'_i`.
Here `0 < i < k` and `1 ≤ p ≤ n` (1-based level); outside these ranges it never holds. -/
def IsDownCrossing (b b' : State n k) (i p : ℕ) : Prop :=
  p ≤ b.cutAt i ∧ b'.cutAt i < p

/-- The step `b → b'` is an up-crossing of the level `p` by the cut `i`: `b_i < p ≤ b'_i`.
Here `0 < i < k` and `1 ≤ p ≤ n` (1-based level); outside these ranges it never holds. -/
def IsUpCrossing (b b' : State n k) (i p : ℕ) : Prop :=
  b.cutAt i < p ∧ p ≤ b'.cutAt i

/-- The direction of a crossing. -/
inductive Direction
  | down
  | up

/-- The step `b → b'` is a crossing of the level `p` by the cut `i` in the direction `d`. -/
def IsCrossing (d : Direction) (b b' : State n k) (i p : ℕ) : Prop :=
  match d with
  | .down => IsDownCrossing b b' i p
  | .up => IsUpCrossing b b' i p

/-- The left mean `M_i` of a crossing by the cut `i`, `0 < i < k`; `b` is the state before the
step. -/
noncomputable def leftMean (x : Fin n → ℝ) (b : State n k) (i : ℕ) : ℝ :=
  b.centre x i

/-- The right mean `M_{i+1}` of a crossing by the cut `i`, `0 < i < k`; `b` is the state before
the step. -/
noncomputable def rightMean (x : Fin n → ℝ) (b : State n k) (i : ℕ) : ℝ :=
  b.centre x (i + 1)

open Classical in
/-- `D`: the number of steps `b t → b (t+1)`, `t < T`, that are crossings of `p` by `i` in the
direction `d`. -/
noncomputable def crossCount (T : ℕ) (b : ℕ → State n k) (d : Direction) (i p : ℕ) : ℕ :=
  {t ∈ Finset.range T | IsCrossing d (b t) (b (t + 1)) i p}.card

open Classical in
/-- `D^R(z)`: the number of steps `b t → b (t+1)`, `t < T`, that are crossings of `p` by `i` in
the direction `d` with right mean exactly `z`. -/
noncomputable def crossCountRight (x : Fin n → ℝ) (T : ℕ) (b : ℕ → State n k) (d : Direction)
    (i p : ℕ) (z : ℝ) : ℕ :=
  {t ∈ Finset.range T | IsCrossing d (b t) (b (t + 1)) i p ∧ rightMean x (b t) i = z}.card

open Classical in
/-- `D^L(z)`: the number of steps `b t → b (t+1)`, `t < T`, that are crossings of `p` by `i` in
the direction `d` with left mean exactly `z`. -/
noncomputable def crossCountLeft (x : Fin n → ℝ) (T : ℕ) (b : ℕ → State n k) (d : Direction)
    (i p : ℕ) (z : ℝ) : ℕ :=
  {t ∈ Finset.range T | IsCrossing d (b t) (b (t + 1)) i p ∧ leftMean x (b t) i = z}.card

end KMeansLine
