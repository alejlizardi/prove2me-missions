import Definitions.Def_FMS1_StepBridge
import Theorems.Thm_FMS1_StepBridge_hasKPath_of_iso
import Theorems.Thm_FMS1_StepBridge_copy_of_hasKPath
import Theorems.Thm_FMS1_StepBridge_copyCount_lt_iff

open FMS1
open SimpleGraph
open StepBridge

/-- For `k ≥ 3`, `hStep (cycleGraph k) G = Cycbp.step k G`. -/
theorem solution {V : Type*} [Fintype V] (k : ℕ) (hk : 3 ≤ k)
    (G : SimpleGraph V) : hStep (cycleGraph k) G = Cycbp.step k G := by
  ext x y
  show (G ⊔ fromEdgeSet {e : Sym2 V |
      (G ⊔ fromEdgeSet {e}).copyCount (cycleGraph k) > G.copyCount (cycleGraph k)}).Adj x y ↔
    G.Adj x y ∨ (x ≠ y ∧ Cycbp.HasKPath G k x y)
  rw [sup_adj, fromEdgeSet_adj, Set.mem_ofPred_eq, gt_iff_lt,
    copyCount_lt_iff le_sup_left]
  by_cases hxy : G.Adj x y
  · simp [hxy]
  by_cases hne : x = y
  · simp [hne]
  simp only [hxy, false_or, hne, ne_eq, not_false_eq_true, and_true, true_and]
  have hnew : ∀ u v, (G ⊔ fromEdgeSet {s(x, y)}).Adj u v → ¬ G.Adj u v →
      (u = x ∧ v = y) ∨ (u = y ∧ v = x) := fun u v h1 h2 => by
    rw [sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at h1
    rcases h1 with h1 | h1
    · exact absurd h1 h2
    · exact h1.1
  constructor
  · rintro ⟨S, ⟨e⟩, u, v, huv, hn⟩
    have hS : S.Adj x y := by
      rcases hnew u v (S.adj_sub huv) hn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact huv
      · exact huv.symm
    exact hasKPath_of_iso hk S e hS hnew
  · intro hp
    obtain ⟨S, hS, hSxy⟩ := copy_of_hasKPath hk hp
    exact ⟨S, hS, x, y, hSxy, hxy⟩
