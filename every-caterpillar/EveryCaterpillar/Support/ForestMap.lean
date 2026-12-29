import EveryCaterpillar.Support.StepCopy
import EveryCaterpillar.Defs.PathBlocks
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Flatten

/-!
# Lists of lists with prescribed lengths, and the map between two such lists
-/

namespace EveryCaterpillar

/-- A rearrangement of the values of `f` along a list lifts to a rearrangement of the list. -/
theorem exists_perm_of_map_perm {α β : Type*} (f : α → β) {l₁ l₂ : List β} (h : l₁.Perm l₂) :
    ∀ Q : List α, Q.map f = l₁ → ∃ Q' : List α, Q.Perm Q' ∧ Q'.map f = l₂ := by
  induction h with
  | nil => exact fun Q hQ => ⟨Q, .refl _, hQ⟩
  | cons x _ ih =>
    intro Q hQ
    obtain ⟨a, Q, rfl, rfl, h⟩ := List.map_eq_cons_iff.1 hQ
    obtain ⟨Q', h1, h2⟩ := ih Q h
    exact ⟨a :: Q', h1.cons a, by simp [h2]⟩
  | swap x y l =>
    intro Q hQ
    obtain ⟨a, Q, rfl, rfl, h⟩ := List.map_eq_cons_iff.1 hQ
    obtain ⟨b, Q, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 h
    exact ⟨b :: a :: Q, List.Perm.swap _ _ _, by simp⟩
  | trans _ _ ih1 ih2 =>
    intro Q hQ
    obtain ⟨Q', h1, h2⟩ := ih1 Q hQ
    obtain ⟨Q'', h3, h4⟩ := ih2 Q' h2
    exact ⟨Q'', h1.trans h3, h4⟩

/-- A list without repetition can be mapped entry by entry to any list of the same length. -/
theorem exists_map_eq {α β : Type*} (d : β) : ∀ (l : List α) (l' : List β), l.Nodup →
    l.length = l'.length → ∃ f : α → β, l.map f = l' := by
  classical
  intro l
  induction l with
  | nil =>
    intro l' _ h
    exact ⟨fun _ => d, by simpa using (List.length_eq_zero_iff.1 h.symm).symm⟩
  | cons a l ih =>
    intro l' hn h
    cases l' with
    | nil => simp at h
    | cons b l' =>
      obtain ⟨f, hf⟩ := ih l' (List.nodup_cons.1 hn).2 (by simpa using h)
      refine ⟨Function.update f a b, ?_⟩
      rw [List.map_cons, Function.update_self, ← hf]
      congr 1
      refine List.map_congr_left fun c hc => Function.update_of_ne ?_ _ _
      rintro rfl
      exact (List.nodup_cons.1 hn).1 hc

/-- Two lists of lists with the same lengths: the first is mapped to the second by one map. -/
theorem exists_map_map_eq {α β : Type*} (d : β) (P : List (List α)) (Q : List (List β))
    (hn : P.flatten.Nodup) (h : Q.map List.length = P.map List.length) :
    ∃ f : α → β, P.map (List.map f) = Q := by
  obtain ⟨f, hf⟩ := exists_map_eq d P.flatten Q.flatten hn (by
    rw [List.length_flatten, List.length_flatten, h])
  refine ⟨f, List.eq_iff_flatten_eq.2 ⟨by rw [← hf, List.map_flatten], ?_⟩⟩
  rw [h, List.map_map]
  exact List.map_congr_left fun l _ => by simp

end EveryCaterpillar
