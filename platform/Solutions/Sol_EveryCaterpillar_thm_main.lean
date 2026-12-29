import Definitions.Def_EveryCaterpillar_Caterpillar
import Definitions.Def_EveryCaterpillar_Conj1
import Definitions.Def_EveryCaterpillar_S12
import Definitions.Def_FMS1_HProcess
import Definitions.Def_FMS1_MaxRunningTime
import Theorems.Thm_EveryCaterpillar_cor_caterpillar
import Theorems.Thm_EveryCaterpillar_lem_s12
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Order.Lattice.Nat
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Set.Card
import Mathlib.Order.Bounds.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Combinatorics.SimpleGraph.VertexCover
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Group.Even
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Flatten
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Data.List.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Set.List
import Mathlib.Tactic.Tauto
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Equiv.Basic

section

open EveryCaterpillar
open SimpleGraph

theorem solution :
    (∀ n : ℕ, 7 ≤ n → FMS1.maxRunningTime S12 n ≤ 3) ∧
    (∀ n : ℕ, 7 ≤ n → ∀ f : Fin 5 ↪ Fin n,
      (∀ w : Fin n, w ∉ Set.range f →
        (FMS1.hProcess S12 (S12.map f) 1).Adj (f 0) w ∧
        (FMS1.hProcess S12 (S12.map f) 1).Adj (f 1) w) ∧
      FMS1.hProcess S12 (S12.map f) 2 = ⊤) ∧
    (∀ n : ℕ, 7 ≤ n → FMS1.maxRunningTime S12 n ≤ 4) ∧
    (∀ (W : Type*) [Fintype W] (T : SimpleGraph W), IsCaterpillar T → Conj1AtTwoT T) := by
  exact ⟨fun n hn => (lem_s12 n hn).1, fun n hn => (lem_s12 n hn).2,
    fun n hn => (lem_s12 n hn).1.trans (by norm_num), fun _ _ T hT => cor_caterpillar T hT⟩

end
