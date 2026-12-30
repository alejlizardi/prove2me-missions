import Definitions.Def_PerryRainbow_Basic
import Definitions.Def_PerryRainbow_Tower
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Set.Card
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.ZMod.Defs
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Pi
import Mathlib.Combinatorics.SimpleGraph.Walk.Basic

namespace RainbowExample

open PerryRainbow

/-- The colour `c` joins the vertices `u` and `v` of `G_j`: one of them is `(x, L)`, the other is
`(y, R)`, and `y = towerStep c x`. The relation is symmetric in `u` and `v`; two vertices on the
same side are joined by no colour. -/
def towerJoins {j : ℕ} (c : TowerColour j) : TowerVertex j → TowerVertex j → Prop
  | .inl x, .inr y => towerStep c x = y
  | .inr y, .inl x => towerStep c x = y
  | _, _ => False

/-- `cs` lists the colours of the steps of the walk `p` in `G_j`, in order: the list has one entry
for each step, and the `t`-th colour joins the two ends of the `t`-th step. -/
def IsWalkColours {j : ℕ} {u v : TowerVertex j} (p : (tower j).Walk u v)
    (cs : List (TowerColour j)) : Prop :=
  List.Forall₂ (fun d c => towerJoins c d.fst d.snd) p.darts cs

/-- The number of steps of level `i` in a list of colours. The level of the colour `(i, s)` is `i`;
levels are counted from `0`, so the level `1` of the source is `0` here. -/
def levelCount {j : ℕ} (i : Fin j) (cs : List (TowerColour j)) : ℕ :=
  cs.countP fun c => c.1.1 = i

/-- The number of steps of level greater than `i` in a list of colours. -/
def higherCount {j : ℕ} (i : Fin j) (cs : List (TowerColour j)) : ℕ :=
  cs.countP fun c => i < c.1.1

/-- The number of steps of level at most `i` in a list of colours. -/
def lowerCount {j : ℕ} (i : Fin j) (cs : List (TowerColour j)) : ℕ :=
  cs.countP fun c => c.1.1 ≤ i

end RainbowExample
