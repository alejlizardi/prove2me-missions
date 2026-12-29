import FMS1.Defs.RunningTime
import EveryCaterpillar.Defs.PathBlocks
import Mathlib.Data.Set.Card
import EveryCaterpillar.Support.Copy
import EveryCaterpillar.Support.ForestLists
import EveryCaterpillar.Proofs.LemForestUnequal
import EveryCaterpillar.Proofs.LemForestEqual
import EveryCaterpillar.Proofs.LemForestMatching

namespace EveryCaterpillar

open SimpleGraph

/-- The lengths of the listed paths add up to the number of vertices. -/
theorem IsPathBlocks.sum_length {S : Type*} [Fintype S] {F : SimpleGraph S} {P : List (List S)}
    (hP : IsPathBlocks F P) : (P.map List.length).sum = Fintype.card S := by
  classical
  rw [← List.length_flatten, ← List.toFinset_card_of_nodup hP.nodup, ← Finset.card_univ]
  congr 1
  ext v
  simpa using hP.mem v

/-- A listed path with at least two vertices gives an edge. -/
theorem IsPathBlocks.exists_adj {S : Type*} {F : SimpleGraph S} {P : List (List S)}
    (hP : IsPathBlocks F P) {l : List S} (hl : l ∈ P) (h : 2 ≤ l.length) : ∃ u v, F.Adj u v := by
  match l, h with
  | u :: v :: t, _ => exact ⟨u, v, (hP.adj_iff u v).2 ⟨_, hl, Or.inl ⟨[], t, by simp⟩⟩⟩

/-- An edge lies in a listed path with at least two vertices. -/
theorem IsPathBlocks.exists_two_le {S : Type*} {F : SimpleGraph S} {P : List (List S)}
    (hP : IsPathBlocks F P) {u v : S} (h : F.Adj u v) : ∃ l ∈ P, 2 ≤ l.length := by
  obtain ⟨l, hl, h | h⟩ := (hP.adj_iff u v).1 h
  · exact ⟨l, hl, by simpa using h.length_le⟩
  · exact ⟨l, hl, by simpa using h.length_le⟩

/-- The number of rounds of a linear forest `F` on its own vertex set, from any graph `H` that contains
`F`. With `s ≥ 2` vertices and `e` edges it is at most `e + 3s - 6`. If `F` has an edge and an isolated
vertex, it is at most 4. -/
theorem lem_forest_rounds {S : Type*} [Fintype S] (F : SimpleGraph S) (P : List (List S))
    (hP : IsPathBlocks F P) (H : SimpleGraph S) (hH : F ≤ H) :
    (2 ≤ Fintype.card S → FMS1.runningTime F H + 6 ≤ F.edgeSet.ncard + 3 * Fintype.card S) ∧
    ((∃ u v, F.Adj u v) → (∃ w, ∀ v, ¬ F.Adj w v) → FMS1.runningTime F H ≤ 4) := by
  constructor
  · intro hs
    by_cases hne : ∃ l ∈ P, ∃ l' ∈ P, l.length ≠ l'.length
    · have h4 := runningTime_le_of_eq_top (lem_forest_unequal F P hP hne H hH)
      obtain ⟨l, hl, l', hl', hd⟩ := hne
      have p1 := List.length_pos_of_ne_nil (hP.ne_nil l hl)
      have p2 := List.length_pos_of_ne_nil (hP.ne_nil l' hl')
      have h3 : 3 ≤ Fintype.card S := by
        obtain ⟨m, hm⟩ := exists_perm_cons_cons hl hl' (fun e => hd (by rw [e]))
        rw [← hP.sum_length, (hm.map List.length).sum_eq]
        simp only [List.map_cons, List.sum_cons]
        omega
      have he : 0 < F.edgeSet.ncard := by
        have : ∃ u v, F.Adj u v := by
          rcases Nat.lt_or_ge l.length 2 with h | h
          · exact hP.exists_adj hl' (by omega)
          · exact hP.exists_adj hl h
        obtain ⟨u, v, h⟩ := this
        exact (Set.ncard_pos (Set.toFinite _)).2 ⟨s(u, v), h⟩
      omega
    · push Not at hne
      have hP0 : P ≠ [] := by
        rintro rfl
        have := hP.sum_length
        simp at this
        omega
      obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil P hP0
      have hall : ∀ m ∈ P, m.length = l.length := fun m hm => hne m hm l hl
      have hsum : P.length * l.length = Fintype.card S := by
        rw [← hP.sum_length, List.eq_replicate_of_mem (a := l.length) (l := P.map List.length)
          (by simpa using hall)]
        simp
      have p1 := List.length_pos_of_ne_nil (hP.ne_nil l hl)
      have hc := List.length_pos_of_ne_nil hP0
      rcases Nat.lt_or_ge l.length 3 with h | h
      · rcases Nat.lt_or_ge l.length 2 with h' | h'
        · have hF : F = ⊥ := by
            refine eq_bot_iff.2 fun u v huv => ?_
            obtain ⟨m, hm, h2⟩ := hP.exists_two_le huv
            have := hall m hm
            omega
          subst hF
          rw [runningTime_bot]
          omega
        · have h2 : l.length = 2 := by omega
          have := lem_forest_matching F P hP hP0 (fun m hm => (hall m hm).trans h2) H hH
          rw [h2] at hsum
          omega
      · have := lem_forest_equal F P hP hP0 l.length h hall H hH
        have : P.length * 3 ≤ P.length * l.length := Nat.mul_le_mul_left _ h
        omega
  · rintro ⟨u, v, huv⟩ ⟨w, hw⟩
    obtain ⟨l, hl, h2⟩ := hP.exists_two_le huv
    obtain ⟨m, hm, hwm⟩ := List.mem_flatten.1 (hP.mem w)
    refine runningTime_le_of_eq_top (lem_forest_unequal F P hP ⟨l, hl, m, hm, ?_⟩ H hH)
    intro e
    obtain ⟨A, C, rfl⟩ := List.append_of_mem hwm
    rcases C with _ | ⟨c, C⟩
    · rcases List.eq_nil_or_concat A with rfl | ⟨A, c, rfl⟩
      · simp at e; omega
      · exact hw c ((hP.adj_iff w c).2 ⟨_, hm, Or.inr ⟨A, [], by simp⟩⟩)
    · exact hw c ((hP.adj_iff w c).2 ⟨_, hm, Or.inl ⟨A, C, by simp⟩⟩)

end EveryCaterpillar
