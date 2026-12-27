import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic

namespace KMeansLine

/-- Gluing: `e j` is one of the two neighbouring values of `s` (picked by `chi`), and `s' j` is one
of the two neighbouring values of `e`. -/
theorem lem_S_glue (A B : ℕ) (s s' e : ℕ → Bool) (chi : ℕ → ℕ)
    (hA : s' A = s A) (hB : s' B = s B)
    (hchi : ∀ j, A < j → j ≤ B → chi j ≤ j ∧ j ≤ chi j + 1 ∧ A ≤ chi j)
    (hs : ∀ j, A < j → j ≤ B → e j = s (chi j))
    (he : ∀ j, A < j → j < B → s' j = e j ∨ s' j = e (j + 1)) :
    ∃ phi : ℕ → ℕ,
      Set.MapsTo phi (Set.Icc A B) (Set.Icc A B) ∧
      MonotoneOn phi (Set.Icc A B) ∧
      (∀ j ∈ Set.Icc A B, |(phi j : ℤ) - (j : ℤ)| ≤ 1) ∧
      (∀ j ∈ Set.Icc A B, s' j = s (phi j)) ∧
      ∀ i, A < i → i < B → (∀ j, A < j → j ≤ B → chi j ≠ i) → i ∉ phi '' Set.Icc A B := by
  classical
  let phi : ℕ → ℕ := fun j =>
    if j = A then A else if j = B then B else if s' j = e j then chi j else chi (j + 1)
  have key : ∀ j, A ≤ j → j ≤ B → (j = A ∧ phi j = A) ∨ (j = B ∧ phi j = B) ∨
      (A < j ∧ j < B ∧ s' j = e j ∧ phi j = chi j) ∨
      (A < j ∧ j < B ∧ s' j = e (j + 1) ∧ phi j = chi (j + 1)) := by
    intro j h1 h2
    by_cases a : j = A
    · left; exact ⟨a, by simp [phi, a]⟩
    by_cases b : j = B
    · right; left; exact ⟨b, by simp only [phi, if_neg a, if_pos b]⟩
    have h3 : A < j := by omega
    have h4 : j < B := by omega
    right; right
    by_cases c : s' j = e j
    · left; exact ⟨h3, h4, c, by simp only [phi, if_neg a, if_neg b, if_pos c]⟩
    · right
      exact ⟨h3, h4, (he j h3 h4).resolve_left c,
        by simp only [phi, if_neg a, if_neg b, if_neg c]⟩
  refine ⟨phi, ?_, ?_, ?_, ?_, ?_⟩
  · rintro j ⟨h1, h2⟩
    have k := key j h1 h2
    have c1 := hchi j
    have c2 := hchi (j + 1)
    exact ⟨by omega, by omega⟩
  · rintro a ⟨h1, h2⟩ b ⟨h3, h4⟩ hab
    rcases Nat.eq_or_lt_of_le hab with h | h
    · rw [h]
    have k := key a h1 h2
    have k' := key b h3 h4
    have c1 := hchi a
    have c2 := hchi (a + 1)
    have c3 := hchi b
    have c4 := hchi (b + 1)
    by_cases hb : b = a + 1
    · subst hb
      omega
    · omega
  · rintro j ⟨h1, h2⟩
    have k := key j h1 h2
    have c1 := hchi j
    have c2 := hchi (j + 1)
    rw [abs_le]
    constructor <;> omega
  · rintro j ⟨h1, h2⟩
    rcases key j h1 h2 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b, c, f⟩ | ⟨a, b, c, f⟩
    · rw [b, a, hA]
    · rw [b, a, hB]
    · rw [f, c, hs j a h2]
    · rw [f, c, hs (j + 1) (by omega) b]
  · rintro i hi1 hi2 hav ⟨j, ⟨h1, h2⟩, hj⟩
    have k := key j h1 h2
    have c1 := hav j
    have c2 := hav (j + 1)
    omega

/-- The sign of `d j` is `s j` or `s (j - 1)`. -/
theorem lem_S_sign (A B : ℕ) (s : ℕ → Bool) (d : ℕ → ℝ)
    (hpos : ∀ j, A < j → j ≤ B → s (j - 1) = true → s j = true → 0 < d j)
    (hneg : ∀ j, A < j → j ≤ B → s (j - 1) = false → s j = false → d j < 0)
    (j : ℕ) (h1 : A < j) (h2 : j ≤ B) (h : ¬ decide (0 ≤ d j) = s j) :
    decide (0 ≤ d j) = s (j - 1) := by
  have p := hpos j h1 h2
  have n := hneg j h1 h2
  cases a : s j <;> cases b : s (j - 1) <;> simp_all
  exact absurd (hpos j h1 h2 b a) (not_lt.mpr h.le)

/-- `s' j` is the sign of `d j` or of `d (j + 1)`. -/
theorem lem_S_sum (b : Bool) (x y : ℝ) (h : b = true ↔ 0 ≤ x + y) :
    b = decide (0 ≤ x) ∨ b = decide (0 ≤ y) := by
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y <;> cases b <;> simp_all <;> linarith

/-- **S (one step).** Let `s`, `s'` be Boolean words on `[A, B]` with the same end values, and let
`d` be reals indexed by `A < j ≤ B`, such that `s (j-1) = s j = true` implies `d j > 0`,
`s (j-1) = s j = false` implies `d j < 0`, and for `A < j < B`, `s' j = true` iff
`d j + d (j+1) ≥ 0`. Then `s' = s ∘ phi` on `[A, B]` for some `phi` mapping `[A, B]` into itself,
non-decreasing there, with `|phi j - j| ≤ 1`. If moreover `s' i ≠ s i` and
(`d i = 0` or `d (i+1) = 0`) for some `A < i < B`, then `s (i-1) = s (i+1) ≠ s i` and such a `phi`
can be chosen with `i` not in the image of `[A, B]`. -/
theorem lem_S (A B : ℕ) (hAB : A ≤ B) (s s' : ℕ → Bool) (d : ℕ → ℝ)
    (hA : s' A = s A) (hB : s' B = s B)
    (hpos : ∀ j, A < j → j ≤ B → s (j - 1) = true → s j = true → 0 < d j)
    (hneg : ∀ j, A < j → j ≤ B → s (j - 1) = false → s j = false → d j < 0)
    (hstep : ∀ j, A < j → j < B → (s' j = true ↔ 0 ≤ d j + d (j + 1))) :
    (∃ phi : ℕ → ℕ,
      Set.MapsTo phi (Set.Icc A B) (Set.Icc A B) ∧
      MonotoneOn phi (Set.Icc A B) ∧
      (∀ j ∈ Set.Icc A B, |(phi j : ℤ) - (j : ℤ)| ≤ 1) ∧
      (∀ j ∈ Set.Icc A B, s' j = s (phi j))) ∧
    ∀ i : ℕ, A < i → i < B → s' i ≠ s i → (d i = 0 ∨ d (i + 1) = 0) →
      s (i - 1) = s (i + 1) ∧ s (i + 1) ≠ s i ∧
      ∃ phi : ℕ → ℕ,
        Set.MapsTo phi (Set.Icc A B) (Set.Icc A B) ∧
        MonotoneOn phi (Set.Icc A B) ∧
        (∀ j ∈ Set.Icc A B, |(phi j : ℤ) - (j : ℤ)| ≤ 1) ∧
        (∀ j ∈ Set.Icc A B, s' j = s (phi j)) ∧
        i ∉ phi '' Set.Icc A B := by
  classical
  refine ⟨?_, ?_⟩
  · obtain ⟨phi, h1, h2, h3, h4, -⟩ := lem_S_glue A B s s' (fun j => decide (0 ≤ d j))
      (fun j => if decide (0 ≤ d j) = s j then j else j - 1) hA hB
      (by intro j _ _; split_ifs <;> omega)
      (by
        intro j a b
        split_ifs with h
        · exact h
        · exact lem_S_sign A B s d hpos hneg j a b h)
      (fun j a b => lem_S_sum _ _ _ (hstep j a b))
    exact ⟨phi, h1, h2, h3, h4⟩
  · intro i hi1 hi2 hne hz
    have p1 := hpos i hi1 hi2.le
    have n1 := hneg i hi1 hi2.le
    have p2 := hpos (i + 1) (by omega) hi2
    have n2 := hneg (i + 1) (by omega) hi2
    rw [Nat.add_sub_cancel] at p2 n2
    have st := hstep i hi1 hi2
    have hd : (s' i = true → 0 ≤ d i ∧ 0 ≤ d (i + 1)) ∧
        (s' i = false → d i ≤ 0 ∧ d (i + 1) ≤ 0) := by
      constructor
      · intro h
        have := st.1 h
        rcases hz with z | z <;> constructor <;> linarith
      · intro h
        have : ¬ 0 ≤ d i + d (i + 1) := fun q => by simp [st.2 q] at h
        rcases hz with z | z <;> constructor <;> linarith
    have hl : s (i - 1) = s' i := by
      cases a : s' i <;> cases b : s i <;> cases c : s (i - 1) <;> simp_all <;> linarith
    have hr : s (i + 1) = s' i := by
      cases a : s' i <;> cases b : s i <;> cases c : s (i + 1) <;> simp_all <;> linarith
    refine ⟨hl.trans hr.symm, by rw [hr]; exact hne, ?_⟩
    obtain ⟨phi, h1, h2, h3, h4, h5⟩ := lem_S_glue A B s s'
      (fun j => if j = i ∨ j = i + 1 then s' i else decide (0 ≤ d j))
      (fun j => if j = i then i - 1 else if j = i + 1 then i + 1 else
        if decide (0 ≤ d j) = s j then j else j - 1) hA hB
      (by intro j _ _; split_ifs <;> omega)
      (by
        intro j a b
        by_cases e1 : j = i
        · simp [e1, hl]
        by_cases e2 : j = i + 1
        · simp [e2, hr]
        simp only [e1, e2, or_self, if_false]
        split_ifs with h
        · exact h
        · exact lem_S_sign A B s d hpos hneg j a b h)
      (by
        intro j a b
        have sj := hstep j a b
        by_cases e1 : j = i
        · left; simp [e1]
        by_cases e2 : j = i + 1
        · subst e2
          have q1 : ¬ (i + 1 + 1 = i ∨ i + 1 + 1 = i + 1) := by omega
          rw [if_pos (Or.inr rfl), if_neg q1]
          by_cases hy : 0 ≤ d (i + 1 + 1) <;> cases a1 : s' i <;> cases a2 : s' (i + 1) <;>
            simp_all <;> linarith
        by_cases e3 : j + 1 = i
        · subst e3
          have q1 : ¬ (j = j + 1 ∨ j = j + 1 + 1) := by omega
          rw [if_neg q1, if_pos (Or.inl rfl)]
          by_cases hy : 0 ≤ d j <;> cases a1 : s' (j + 1) <;> cases a2 : s' j <;>
            simp_all <;> linarith
        have q1 : ¬ (j = i ∨ j = i + 1) := by omega
        have q2 : ¬ (j + 1 = i ∨ j + 1 = i + 1) := by omega
        rw [if_neg q1, if_neg q2]
        exact lem_S_sum _ _ _ sj)
    refine ⟨phi, h1, h2, h3, h4, h5 i hi1 hi2 ?_⟩
    intro j _ _
    split_ifs <;> omega

end KMeansLine
