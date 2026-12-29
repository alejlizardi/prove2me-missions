import EveryCaterpillar.Defs.PathBlocks
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.List.FinRange

/-!
# The path graph as a linear forest with one path
-/

namespace EveryCaterpillar

open SimpleGraph

/-- Two entries are neighbours in the list `0, ..., a-1`, in this order, when they are consecutive
numbers. -/
theorem pair_infix_finRange {a : ℕ} (u v : Fin a) :
    [u, v] <:+: List.finRange a ↔ u.val + 1 = v.val := by
  constructor
  · rintro ⟨s, t, h⟩
    have h1 : (List.finRange a)[s.length]? = some u := by rw [← h]; simp
    have h2 : (List.finRange a)[s.length + 1]? = some v := by rw [← h]; simp
    obtain ⟨_, h1⟩ := List.getElem?_eq_some_iff.1 h1
    obtain ⟨_, h2⟩ := List.getElem?_eq_some_iff.1 h2
    rw [← h1, ← h2]
    simp
  · intro h
    have hu : u.val < (List.finRange a).length := by simp
    have hv : v.val < (List.finRange a).length := by simp
    have e1 := List.drop_eq_getElem_cons hu
    have e2 := List.drop_eq_getElem_cons hv
    rw [List.getElem_finRange] at e1 e2
    refine ⟨(List.finRange a).take u.val, (List.finRange a).drop (v.val + 1), ?_⟩
    calc (List.finRange a).take u.val ++ [u, v] ++ (List.finRange a).drop (v.val + 1)
        = (List.finRange a).take u.val ++ (u :: v :: (List.finRange a).drop (v.val + 1)) := by simp
      _ = (List.finRange a).take u.val ++ (List.finRange a).drop u.val := by
          rw [e1, h, e2]
          simp
      _ = List.finRange a := List.take_append_drop _ _

/-- The path graph on `a ≥ 1` vertices is the linear forest with the single list `0, ..., a-1`. -/
theorem isPathBlocks_pathGraph {a : ℕ} (ha : 1 ≤ a) :
    IsPathBlocks (pathGraph a) [List.finRange a] where
  nodup := by simpa using List.nodup_finRange a
  mem v := by simp
  ne_nil l hl := by
    obtain rfl := List.mem_singleton.1 hl
    intro h
    have := congrArg List.length h
    simp at this
    omega
  adj_iff u v := by
    simp [Consec, pair_infix_finRange, pathGraph_adj]

end EveryCaterpillar
