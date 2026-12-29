import EveryCaterpillar.Defs.PathBlocks
import Mathlib.Data.Set.List
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Tauto

/-! A graph whose vertices can be numbered so that adjacent means "numbers differ by one" is a disjoint
union of paths. -/

namespace EveryCaterpillar

/-- Consecutive entries of a list with a new head. -/
theorem consec_cons_cons {S : Type*} (n m : S) (l : List S) (u v : S) :
    Consec (n :: m :: l) u v ↔ (u = n ∧ v = m) ∨ (v = n ∧ u = m) ∨ Consec (m :: l) u v := by
  unfold Consec
  rw [List.infix_cons_iff, List.infix_cons_iff (a := n)]
  simp only [List.cons_prefix_cons, List.nil_prefix, and_true]
  tauto

/-- A list with one entry has no consecutive entries. -/
theorem not_consec_singleton {S : Type*} (n u v : S) : ¬ Consec [n] u v := by
  rintro (h | h) <;> simpa using h.length_le

/-- Consecutive entries are preserved and reflected by an injective map. -/
theorem consec_map {S S' : Type*} {h : S → S'} (hh : Function.Injective h) (l : List S) (u v : S) :
    Consec (l.map h) (h u) (h v) ↔ Consec l u v := by
  have key : ∀ a b : S, [h a, h b] <:+: l.map h ↔ [a, b] <:+: l := by
    intro a b
    constructor
    · intro hi
      obtain ⟨l', hl', e⟩ := List.infix_map_iff.1 hi
      have : l' = [a, b] := (List.map_injective_iff.2 hh) (by simpa using e.symm)
      exact this ▸ hl'
    · intro hi
      exact hi.map h
  unfold Consec
  rw [key, key]

/-- The numbers below `n` with property `p`, cut into lists of consecutive numbers. Every list runs
downwards; if `n - 1` has the property, it is the first entry of the first list. -/
theorem exists_nat_blocks (p : ℕ → Prop) (n : ℕ) : ∃ P : List (List ℕ),
    P.flatten.Nodup ∧ (∀ i, i ∈ P.flatten ↔ i < n ∧ p i) ∧ (∀ l ∈ P, l ≠ []) ∧
    (∀ u v, (∃ l ∈ P, Consec l u v) ↔ (u + 1 = v ∨ v + 1 = u) ∧ (u < n ∧ p u) ∧ (v < n ∧ p v)) ∧
    ∀ m, n = m + 1 → p m → ∃ l P', P = (m :: l) :: P' := by
  induction n with
  | zero => exact ⟨[], by simp, by simp, by simp, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨P, h1, h2, h3, h4, h5⟩ := ih
    by_cases hn : p n
    · have hnot : n ∉ P.flatten := fun h => absurd ((h2 n).1 h).1 (lt_irrefl n)
      have hmem : ∀ i, (i = n ∨ i < n ∧ p i) ↔ i < n + 1 ∧ p i := by
        intro i
        constructor
        · rintro (rfl | h)
          · exact ⟨Nat.lt_succ_self _, hn⟩
          · exact ⟨by omega, h.2⟩
        · rintro ⟨h, hp⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
          · exact Or.inr ⟨h, hp⟩
          · exact Or.inl h
      by_cases hm : ∃ m, n = m + 1 ∧ p m
      · obtain ⟨m, rfl, hpm⟩ := hm
        obtain ⟨l, P', rfl⟩ := h5 m rfl hpm
        refine ⟨((m + 1) :: m :: l) :: P', ?_, ?_, ?_, ?_, ?_⟩
        · exact List.nodup_cons.2 ⟨hnot, h1⟩
        · intro i
          rw [← hmem, ← h2]
          exact List.mem_cons
        · intro l' hl'
          rcases List.mem_cons.1 hl' with rfl | hl'
          · exact List.cons_ne_nil _ _
          · exact h3 l' (List.mem_cons_of_mem _ hl')
        · intro u v
          have h4' := h4 u v
          simp only [List.mem_cons, exists_eq_or_imp] at h4' ⊢
          rw [consec_cons_cons, or_assoc, or_assoc, h4', ← hmem u, ← hmem v]
          constructor
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h)
            · exact ⟨Or.inr rfl, Or.inl rfl, Or.inr ⟨by omega, hpm⟩⟩
            · exact ⟨Or.inl rfl, Or.inr ⟨by omega, hpm⟩, Or.inl rfl⟩
            · exact ⟨h.1, Or.inr h.2.1, Or.inr h.2.2⟩
          · rintro ⟨h, hu | hu, hv | hv⟩
            · omega
            · exact Or.inl ⟨hu, by omega⟩
            · exact Or.inr (Or.inl ⟨hv, by omega⟩)
            · exact Or.inr (Or.inr ⟨h, hu, hv⟩)
        · intro m' hm' _
          obtain rfl : m + 1 = m' := by omega
          exact ⟨_, _, rfl⟩
      · refine ⟨[n] :: P, ?_, ?_, ?_, ?_, ?_⟩
        · exact List.nodup_cons.2 ⟨hnot, h1⟩
        · intro i
          rw [← hmem, ← h2]
          exact List.mem_cons
        · intro l' hl'
          rcases List.mem_cons.1 hl' with rfl | hl'
          · exact List.cons_ne_nil _ _
          · exact h3 l' hl'
        · intro u v
          simp only [List.mem_cons, exists_eq_or_imp]
          rw [h4, ← hmem u, ← hmem v]
          constructor
          · rintro (h | h)
            · exact absurd h (not_consec_singleton _ _ _)
            · exact ⟨h.1, Or.inr h.2.1, Or.inr h.2.2⟩
          · rintro ⟨h, hu | hu, hv | hv⟩
            · omega
            · exact absurd ⟨v, by omega, hv.2⟩ hm
            · exact absurd ⟨u, by omega, hu.2⟩ hm
            · exact Or.inr ⟨h, hu, hv⟩
        · intro m' hm' _
          obtain rfl : n = m' := by omega
          exact ⟨_, _, rfl⟩
    · have hmem : ∀ i, (i < n ∧ p i) ↔ i < n + 1 ∧ p i := by
        intro i
        constructor
        · exact fun h => ⟨by omega, h.2⟩
        · rintro ⟨h, hp⟩
          have : i ≠ n := by
            rintro rfl
            exact hn hp
          exact ⟨by omega, hp⟩
      refine ⟨P, h1, ?_, h3, ?_, ?_⟩
      · intro i
        rw [h2, hmem]
      · intro u v
        rw [h4, hmem, hmem]
      · intro m hm hp
        obtain rfl : n = m := by omega
        exact absurd hp hn

/-- If the vertices of `F` have different numbers below `n`, and adjacent means that the numbers differ
by one, then `F` is a disjoint union of paths. -/
theorem exists_pathBlocks_of_numbering {S : Type*} (F : SimpleGraph S) (h : S → ℕ)
    (hh : Function.Injective h) (n : ℕ) (hn : ∀ s, h s < n)
    (hF : ∀ u v, F.Adj u v ↔ h u + 1 = h v ∨ h v + 1 = h u) : ∃ P, IsPathBlocks F P := by
  obtain ⟨Q, h1, h2, h3, h4, -⟩ := exists_nat_blocks (fun i => i ∈ Set.range h) n
  have lift1 : ∀ l : List ℕ, (∀ i ∈ l, i ∈ Set.range h) → ∃ l' : List S, l'.map h = l := by
    intro l hl
    have : l ∈ Set.range (List.map h) := by
      rw [Set.range_list_map]
      exact hl
    exact this
  have lift2 : ∃ P : List (List S), P.map (List.map h) = Q := by
    have : Q ∈ Set.range (List.map (List.map h)) := by
      rw [Set.range_list_map]
      intro l hl
      exact lift1 l fun i hi => ((h2 i).1 (List.mem_flatten.2 ⟨l, hl, hi⟩)).2
    exact this
  obtain ⟨P, rfl⟩ := lift2
  rw [← List.map_flatten] at h1 h2
  refine ⟨P, h1.of_map h, ?_, ?_, ?_⟩
  · intro v
    obtain ⟨w, hw, e⟩ := List.mem_map.1 ((h2 (h v)).2 ⟨hn v, v, rfl⟩)
    exact hh e ▸ hw
  · rintro l hl rfl
    exact h3 [] (List.mem_map.2 ⟨[], hl, rfl⟩) rfl
  · intro u v
    have := h4 (h u) (h v)
    rw [hF]
    constructor
    · intro hc
      obtain ⟨l, hl, hc⟩ := this.2 ⟨hc, ⟨hn u, u, rfl⟩, hn v, v, rfl⟩
      obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
      exact ⟨l', hl', (consec_map hh _ _ _).1 hc⟩
    · rintro ⟨l, hl, hc⟩
      exact (this.1 ⟨_, List.mem_map.2 ⟨l, hl, rfl⟩, (consec_map hh _ _ _).2 hc⟩).1

end EveryCaterpillar
