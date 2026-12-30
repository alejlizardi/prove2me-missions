import Definitions.Def_PerryRainbow_Tower
import Definitions.Def_RainbowExample_TowerWalk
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

theorem lem_nowalk (j : ℕ) (hj : 1 ≤ j) (v : TowerVertex j) (p : (tower j).Walk v v)
    (cs : List (TowerColour j)) (hcs : IsWalkColours p cs) (hp : 1 ≤ p.length) :
    ¬ cs.Nodup := by sorry

end RainbowExample
