/-
# Directed simple paths: generic list lemmas (used by the upper bound)

* `Walk A l`  : consecutive elements of `l` are arcs of the digraph `A`.
* `IsEnd x l` : `x` is the first or the last element of `l`.
* `cnt S l`   : number of elements of `l` in the finite set `S`.
* `allin_or_allout` : a walk that avoids the "ports" `T` of `S` lies entirely inside or entirely
  outside `S` (if every arc between `S` and the rest of `X` touches `T`).
* `split2`    : a list without repetitions splits at two given vertices.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Count

namespace RhoMin

variable {V : Type*} [DecidableEq V]

set_option linter.unusedSectionVars false

def Walk (A : V → V → Prop) : List V → Prop
  | [] => True
  | [_] => True
  | x :: y :: l => A x y ∧ Walk A (y :: l)

def IsEnd (x : V) (l : List V) : Prop := l.head? = some x ∨ l.getLast? = some x

def cnt (S : Finset V) (l : List V) : ℕ := l.countP (fun x => decide (x ∈ S))

variable {A : V → V → Prop}

theorem walk_cons_iff (x : V) (l : List V) :
    Walk A (x :: l) ↔ Walk A l ∧ ∀ y ∈ l.head?, A x y := by
  cases l with
  | nil => simp [Walk]
  | cons y l => simp [Walk, and_comm]

theorem walk_append : ∀ (l₁ l₂ : List V), Walk A (l₁ ++ l₂) ↔
    Walk A l₁ ∧ Walk A l₂ ∧ ∀ x ∈ l₁.getLast?, ∀ y ∈ l₂.head?, A x y
  | [], l₂ => by simp [Walk]
  | [x], l₂ => by
    rw [List.singleton_append, walk_cons_iff]; simp [Walk]
  | x :: y :: l, l₂ => by
    have ih := walk_append (y :: l) l₂
    show (A x y ∧ Walk A ((y :: l) ++ l₂)) ↔ (A x y ∧ Walk A (y :: l)) ∧ Walk A l₂ ∧
      ∀ a ∈ (x :: y :: l).getLast?, ∀ b ∈ l₂.head?, A a b
    rw [ih, List.getLast?_cons_cons]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h1, h2⟩, h3, h4⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨h1, h2, h3, h4⟩

theorem Walk.left {l₁ l₂ : List V} (h : Walk A (l₁ ++ l₂)) : Walk A l₁ := ((walk_append _ _).1 h).1
theorem Walk.right {l₁ l₂ : List V} (h : Walk A (l₁ ++ l₂)) : Walk A l₂ :=
  ((walk_append _ _).1 h).2.1

/-- The arc into the vertex after `s`. -/
theorem Walk.junc_left {s t : List V} {p : V} (h : Walk A (s ++ p :: t)) (hs : s ≠ []) :
    A (s.getLast hs) p := by
  have := ((walk_append _ _).1 h).2.2 (s.getLast hs) (by simp [List.getLast?_eq_some_getLast hs]) p (by simp)
  exact this

/-- The arc out of the vertex before `t`. -/
theorem Walk.junc_right {t : List V} {p : V} (h : Walk A (p :: t)) (ht : t ≠ []) :
    A p (t.head ht) := by
  rw [walk_cons_iff] at h
  exact h.2 _ (by simp [List.head?_eq_some_head ht])

/-- A walk avoiding the ports `T` stays inside `S` or outside `S`. -/
theorem allin_or_allout (X S T : Finset V)
    (hS : ∀ u v, u ∈ X → v ∈ X → A u v → u ∉ T → v ∉ T → (u ∈ S ↔ v ∈ S)) :
    ∀ l : List V, Walk A l → (∀ x ∈ l, x ∈ X) → (∀ x ∈ l, x ∉ T) →
      (∀ x ∈ l, x ∈ S) ∨ (∀ x ∈ l, x ∉ S)
  | [], _, _, _ => Or.inl (by simp)
  | [x], _, _, _ => by by_cases h : x ∈ S <;> simp [h]
  | x :: y :: l, hw, hX, hT => by
    have hw' : Walk A (y :: l) := hw.2
    have ih := allin_or_allout X S T hS (y :: l) hw' (fun z hz => hX z (by simp [hz]))
      (fun z hz => hT z (by simp [hz]))
    have hxy := hS x y (hX x (by simp)) (hX y (by simp)) hw.1 (hT x (by simp)) (hT y (by simp))
    rcases ih with ih | ih
    · left; intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact hxy.2 (ih y (by simp))
      · exact ih z hz
    · right; intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact fun h => ih y (by simp) (hxy.1 h)
      · exact ih z hz

/-- A list without repetitions, split at two distinct vertices. -/
theorem split2 (l : List V) (p q : V) (hpq : p ≠ q) :
    (p ∉ l ∧ q ∉ l) ∨ (∃ s t, l = s ++ p :: t ∧ q ∉ l) ∨ (∃ s t, l = s ++ q :: t ∧ p ∉ l) ∨
      (∃ s m t, l = s ++ p :: (m ++ q :: t)) ∨ (∃ s m t, l = s ++ q :: (m ++ p :: t)) := by
  by_cases hp : p ∈ l <;> by_cases hq : q ∈ l
  · obtain ⟨s, t, rfl⟩ := List.append_of_mem hp
    rcases List.mem_append.1 hq with hq | hq
    · obtain ⟨s1, m, rfl⟩ := List.append_of_mem hq
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨s1, m, t, by simp⟩)))
    · rcases List.mem_cons.1 hq with hq | hq
      · exact absurd hq.symm hpq
      · obtain ⟨m, t1, rfl⟩ := List.append_of_mem hq
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨s, m, t1, rfl⟩)))
  · obtain ⟨s, t, rfl⟩ := List.append_of_mem hp
    exact Or.inr (Or.inl ⟨s, t, rfl, hq⟩)
  · obtain ⟨s, t, rfl⟩ := List.append_of_mem hq
    exact Or.inr (Or.inr (Or.inl ⟨s, t, rfl, hp⟩))
  · exact Or.inl ⟨hp, hq⟩

/-- In a list without repetitions, a nonempty list whose first and last elements agree has length 1. -/
theorem length_one_of_head_eq_last {l : List V} (hnd : l.Nodup) (hl : l ≠ [])
    (h : l.head hl = l.getLast hl) : l.length = 1 := by
  rcases l with _ | ⟨x, _ | ⟨y, r⟩⟩
  · exact absurd rfl hl
  · rfl
  · exfalso
    simp only [List.head_cons, List.getLast_cons_cons] at h
    have hmem : (y :: r).getLast (List.cons_ne_nil _ _) ∈ y :: r := List.getLast_mem _
    rw [← h] at hmem
    exact (List.nodup_cons.1 hnd).1 hmem

theorem cnt_append (S : Finset V) (l₁ l₂ : List V) : cnt S (l₁ ++ l₂) = cnt S l₁ + cnt S l₂ := by
  simp [cnt, List.countP_append]

theorem cnt_cons (S : Finset V) (x : V) (l : List V) :
    cnt S (x :: l) = cnt S l + if x ∈ S then 1 else 0 := by
  simp [cnt, List.countP_cons]

theorem cnt_le_length (S : Finset V) (l : List V) : cnt S l ≤ l.length := List.countP_le_length

theorem cnt_eq_zero {S : Finset V} {l : List V} (h : ∀ x ∈ l, x ∉ S) : cnt S l = 0 := by
  simp only [cnt, List.countP_eq_zero, decide_eq_true_eq]; exact h

theorem cnt_le_one_of_subsingleton {S : Finset V} {l : List V} (hnd : l.Nodup) (x : V)
    (h : ∀ y ∈ l, y ∈ S → y = x) : cnt S l ≤ 1 := by
  have : cnt S l = (l.filter (fun y => decide (y ∈ S))).length := by
    simp [cnt, List.countP_eq_length_filter]
  rw [this]
  have hnd' : (l.filter (fun y => decide (y ∈ S))).Nodup := hnd.filter _
  have hsub : ∀ y ∈ l.filter (fun y => decide (y ∈ S)), y = x := by
    intro y hy; simp only [List.mem_filter, decide_eq_true_eq] at hy; exact h y hy.1 hy.2
  rcases hf : l.filter (fun y => decide (y ∈ S)) with _ | ⟨u, _ | ⟨v, r⟩⟩
  · simp
  · simp
  · exfalso
    rw [hf] at hnd' hsub
    have hu := hsub u (by simp)
    have hv := hsub v (by simp)
    exact (List.nodup_cons.1 hnd').1 (by simp [hu, hv])

end RhoMin
