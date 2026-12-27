import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Set.Defs

namespace KMeansLine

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
        i ∉ phi '' Set.Icc A B := by sorry

end KMeansLine
