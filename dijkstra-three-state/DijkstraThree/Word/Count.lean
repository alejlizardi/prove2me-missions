import DijkstraThree.Word.Step
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Fin

namespace DijkstraThree

theorem enMid_map (m : ℕ) (f : ℕ → Sym) : enMid ((List.range (m + 1)).map f) =
    ∑ j ∈ Finset.range m, if f j = .R ∨ f (j + 1) = .L then 1 else 0 := by
  induction m generalizing f with
  | zero => simp [enMid]
  | succ m ih =>
    have h := ih (fun j => f (j + 1))
    rw [Finset.sum_range_succ', ← h, List.range_succ_eq_map, List.range_succ_eq_map]
    simp [enMid, Function.comp_def, add_comm]

/-- The number of enabled machines can be read off the word. -/
theorem card_enabled {n : ℕ} (hn : 3 ≤ n) (x : Config n) :
    (Finset.univ.filter fun i : Fin n => Enabled x i).card = enCount (word x) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have h0 : enFront (word x) = if Enabled x ⟨0, by omega⟩ then 1 else 0 := by
    obtain ⟨v, h, -⟩ := word_bot x
    simp only [enabled_bot, h]
    cases symOf (cell x 1 - cell x 0) <;> simp [enFront]
  have h2 : enTop (word x) = if Enabled x ⟨m + 2, by omega⟩ then 1 else 0 := by
    obtain ⟨u, h, -⟩ := word_top x
    have hl : (word x).getLast? = some (symOf (cell x (m + 2) - cell x (m + 1))) := by
      rw [h]; simp
    simp only [enabled_top, enTop, hl, Option.some.injEq]
  have h1 : enMid (word x) =
      ∑ i : Fin (m + 1), if Enabled x ⟨i.val + 1, by omega⟩ then 1 else 0 := by
    rw [word_eq, show m + 3 - 1 = (m + 1) + 1 by omega, enMid_map, ← Fin.sum_univ_eq_sum_range
      (fun j => if ent x j = .R ∨ ent x (j + 1) = .L then 1 else 0)]
    apply Finset.sum_congr rfl
    intro i _
    simp only [enabled_mid x i.val i.isLt]
    rfl
  rw [Finset.card_filter, Fin.sum_univ_succ, Fin.sum_univ_castSucc, enCount, h0, h1, h2]
  exact (add_assoc _ _ _).symm

end DijkstraThree
