/-
# Hamiltonian paths as lists: consecutive pairs, suppression of a vertex, Lemma R for lists

Support for Q-RM-K.3 (RM-K R1.4) and later rows that work on a common interval of the paths.

* `Succ L u v`  : `v` comes right after `u` in the list `L`.
* `LAdj L u v`  : `u`, `v` are consecutive in `L` (either order): an edge of the path `L`.
* `succ_erase`  : after deleting `z` from a duplicate-free list, a consecutive pair was already
                  consecutive, or it is the *shortcut* `u, z, v` around `z`.
* `AltL P V c l`: the steps of `l` alternate between edges of `P` and of `V`, first in `V` iff `c`.
* `reachL`      : Lemma R (`RhoMin.reach`, imported) for two lists with the same elements: from the
                  head of `P` to any other element, by an alternating path whose first step is an
                  edge of `V`.
-/
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Infix

namespace RhoMinK

variable {α : Type*}

/-- `v` comes right after `u` in `L`. -/
def Succ (L : List α) (u v : α) : Prop := ∃ l₁ l₂, L = l₁ ++ u :: v :: l₂

/-- `u`, `v` are consecutive in `L`, in either order. -/
def LAdj (L : List α) (u v : α) : Prop := Succ L u v ∨ Succ L v u

theorem LAdj.symm {L : List α} {u v : α} (h : LAdj L u v) : LAdj L v u := Or.symm h

theorem succ_reverse {L : List α} {u v : α} (h : Succ L u v) : Succ L.reverse v u := by
  obtain ⟨l₁, l₂, rfl⟩ := h
  exact ⟨l₂.reverse, l₁.reverse, by simp⟩

theorem ladj_reverse {L : List α} {u v : α} (h : LAdj L.reverse u v) : LAdj L u v := by
  rcases h with h | h
  · have := succ_reverse h; rw [List.reverse_reverse] at this; exact Or.inr this
  · have := succ_reverse h; rw [List.reverse_reverse] at this; exact Or.inl this

theorem succ_ne {L : List α} (hL : L.Nodup) {u v : α} (h : Succ L u v) : u ≠ v := by
  obtain ⟨l₁, l₂, rfl⟩ := h
  rw [List.nodup_append] at hL
  have := hL.2.1
  simp only [List.nodup_cons, List.mem_cons, not_or] at this
  exact this.1.1

theorem succ_mem {L : List α} {u v : α} (h : Succ L u v) : u ∈ L ∧ v ∈ L := by
  obtain ⟨l₁, l₂, rfl⟩ := h
  simp

/-- The head of a duplicate-free list has no predecessor. -/
theorem not_succ_head {L : List α} (hL : L.Nodup) {u z : α} (hz : L.head? = some z) :
    ¬ Succ L u z := by
  rintro ⟨l₁, l₂, rfl⟩
  rcases l₁ with _ | ⟨a, l₁⟩
  · simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hz
    subst hz
    simp at hL
  · simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hz
    subst hz
    simp at hL

/-- The last element of a duplicate-free list has no successor. -/
theorem not_succ_last {L : List α} (hL : L.Nodup) {z v : α} (hz : L.getLast? = some z) :
    ¬ Succ L z v := by
  intro h
  exact not_succ_head (List.nodup_reverse.2 hL) (by rw [List.head?_reverse]; exact hz)
    (succ_reverse h)

/-- Index form of `Succ`. -/
theorem succ_getElem (L : List α) (i : ℕ) (h : i + 1 < L.length) :
    Succ L L[i] L[i + 1] := by
  refine ⟨L.take i, L.drop (i + 2), ?_⟩
  conv_lhs => rw [← List.take_append_drop i L]
  congr 1
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]

theorem getElem_of_succ {L : List α} {u v : α} (h : Succ L u v) :
    ∃ (i : ℕ) (h : i + 1 < L.length), L[i] = u ∧ L[i + 1] = v := by
  obtain ⟨l₁, l₂, rfl⟩ := h
  refine ⟨l₁.length, by simp, ?_, ?_⟩
  · simp [List.getElem_append_right]
  · rw [List.getElem_append_right (by omega)]
    simp

/-- **Suppression.** After deleting `z` from a duplicate-free list, a consecutive pair `u, v` was
consecutive before, or `u, z, v` were consecutive (the shortcut around `z`). -/
theorem succ_erase [DecidableEq α] {L : List α} (hL : L.Nodup) {z : α} (hz : z ∈ L) {u v : α}
    (h : Succ (L.erase z) u v) : Succ L u v ∨ (Succ L u z ∧ Succ L z v) := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hz
  have hzA : z ∉ A := by
    rw [List.nodup_append] at hL
    exact fun h => hL.2.2 z h z (by simp) rfl
  rw [List.erase_append_right _ hzA, List.erase_cons_head] at h
  obtain ⟨l₁, l₂, h⟩ := h
  rcases List.append_eq_append_iff.1 h with ⟨a', rfl, rfl⟩ | ⟨c', rfl, hc⟩
  · exact Or.inl ⟨A ++ z :: a', l₂, by simp⟩
  · rcases c' with _ | ⟨a, _ | ⟨b, c''⟩⟩
    · simp only [List.nil_append] at hc
      subst hc
      exact Or.inl ⟨l₁ ++ [z], l₂, by simp⟩
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      exact Or.inr ⟨⟨l₁, v :: l₂, by simp⟩, ⟨l₁ ++ [u], l₂, by simp⟩⟩
    · simp only [List.cons_append, List.cons.injEq] at hc
      obtain ⟨rfl, rfl, rfl⟩ := hc
      exact Or.inl ⟨l₁, c'' ++ z :: B, by simp⟩

/-- Undirected form of `succ_erase`. -/
theorem ladj_erase [DecidableEq α] {L : List α} (hL : L.Nodup) {z : α} (hz : z ∈ L) {u v : α}
    (h : LAdj (L.erase z) u v) :
    LAdj L u v ∨ (Succ L u z ∧ Succ L z v) ∨ (Succ L v z ∧ Succ L z u) := by
  rcases h with h | h
  · rcases succ_erase hL hz h with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)
  · rcases succ_erase hL hz h with h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inr h)

/-- Deleting an end creates no new consecutive pair. -/
theorem ladj_erase_end [DecidableEq α] {L : List α} (hL : L.Nodup) {z : α} (hz : z ∈ L)
    (hend : L.head? = some z ∨ L.getLast? = some z) {u v : α} (h : LAdj (L.erase z) u v) :
    LAdj L u v := by
  rcases ladj_erase hL hz h with h | h | h
  · exact h
  · rcases hend with he | he
    · exact absurd h.1 (not_succ_head hL he)
    · exact absurd h.2 (not_succ_last hL he)
  · rcases hend with he | he
    · exact absurd h.1 (not_succ_head hL he)
    · exact absurd h.2 (not_succ_last hL he)

/-- In a duplicate-free list with at least two elements, every element has a neighbour. -/
theorem exists_ladj {L : List α} (hL : L.Nodup) (h2 : 2 ≤ L.length) {z : α} (hz : z ∈ L) :
    ∃ w, w ≠ z ∧ w ∈ L ∧ LAdj L w z := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hz
  rcases B with _ | ⟨b, B⟩
  · rcases List.eq_nil_or_concat A with hA | ⟨A', a, rfl⟩
    · subst hA; simp at h2
    · have hs : Succ (A'.concat a ++ [z]) a z := ⟨A', [], by simp⟩
      exact ⟨a, (succ_ne hL hs), (succ_mem hs).1, Or.inl hs⟩
  · have hs : Succ (A ++ z :: b :: B) z b := ⟨A, B, rfl⟩
    exact ⟨b, (succ_ne hL hs).symm, (succ_mem hs).2, Or.inr hs⟩

/-- `AltL P V c l`: the steps of `l` alternate between edges of `P` (`false`) and of `V` (`true`),
the first step in the colour `c`. -/
def AltL (P V : List α) : Bool → List α → Prop
  | _, [] => True
  | _, [_] => True
  | c, u :: v :: l => (if c then LAdj V u v else LAdj P u v) ∧ AltL P V (!c) (v :: l)

end RhoMinK
