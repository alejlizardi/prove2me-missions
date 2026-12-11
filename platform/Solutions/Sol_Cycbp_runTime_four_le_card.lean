import Definitions.Def_Cycbp_ChordBase
import Definitions.Def_FMS1_Even_RE
import Definitions.Def_FMS1_Even_Upper_NonBip_RepSum
import Theorems.Thm_Cycbp_exists_odd_walk_of_proc_adj
import Theorems.Thm_Cycbp_adj_of_oddWalk_four
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.Fintype.Card
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Finset.Card
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.IntervalCases

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem proc_succ (k : ℕ) (G : SimpleGraph V) (i : ℕ) :
    proc k G (i + 1) = step k (proc k G i) :=
  Function.iterate_succ_apply' _ _ _

theorem le_step (k : ℕ) (G : SimpleGraph V) : G ≤ step k G :=
  fun _ _ h => Or.inl h

theorem proc_mono (k : ℕ) (G : SimpleGraph V) : Monotone (proc k G) :=
  monotone_nat_of_le_succ fun i => by rw [proc_succ]; exact le_step k _

/-- τ_k(G) ≤ t as soon as `G_t = G_{t+1}`. -/
theorem runTime_le {k : ℕ} {G : SimpleGraph V} {t : ℕ}
    (h : proc k G t = proc k G (t + 1)) : runTime k G ≤ t :=
  Nat.sInf_le h

end Cycbp

open Cycbp
open SimpleGraph
universe u

/-- Every graph on `m` vertices has `τ_4(G) ≤ ⌈log₃(2m - 4)⌉`. -/
theorem solution {V : Type u} [Fintype V] (G : SimpleGraph V) :
    runTime 4 G ≤ Nat.clog 3 (2 * Fintype.card V - 4) := by
  set I := Nat.clog 3 (2 * Fintype.card V - 4) with hI
  apply runTime_le
  refine le_antisymm (proc_mono 4 G (Nat.le_succ I)) (fun x y h => ?_)
  obtain ⟨w, hw⟩ := exists_odd_walk_of_proc_adj ⟨2, rfl⟩ G (I + 1) x y h
  exact adj_of_oddWalk_four G x y ((proc 4 G (I + 1)).ne_of_adj h) w hw I
    (Nat.le_pow_clog (by norm_num) _)
