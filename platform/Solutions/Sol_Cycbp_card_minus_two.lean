import Definitions.Def_Cycbp_PathFn
import Mathlib.Data.List.GetD

open Cycbp
universe u

/-- A side of size `≥ n` minus two vertices has size `≥ n - 2`. -/
theorem solution {V : Type u} [Fintype V] [DecidableEq V] (s : V → Bool) (b : Bool) (u w : V) :
    (Finset.univ.filter (fun v => s v = b)).card ≤
      (Finset.univ.filter (fun v => s v = b ∧ v ≠ u ∧ v ≠ w)).card + 2 := by
  have sub : Finset.univ.filter (fun v => s v = b) ⊆
      insert u (insert w (Finset.univ.filter (fun v => s v = b ∧ v ≠ u ∧ v ≠ w))) := by
    intro v hv
    rw [Finset.mem_filter] at hv
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_filter]
    by_cases h1 : v = u
    · exact Or.inl h1
    by_cases h2 : v = w
    · exact Or.inr (Or.inl h2)
    exact Or.inr (Or.inr ⟨Finset.mem_univ _, hv.2, h1, h2⟩)
  exact (Finset.card_le_card sub).trans
    ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_insert_le _ _)))
