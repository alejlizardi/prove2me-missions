import Definitions.Def_KMeansLine_Changes
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Data.Set.Operations
import Mathlib.Order.Monotone.Defs

namespace KMeansLine

theorem lem_W (A B : ℕ) (hAB : A ≤ B) (s : ℕ → Bool) (phi : ℕ → ℕ)
    (hmaps : Set.MapsTo phi (Set.Icc A B) (Set.Icc A B))
    (hmono : MonotoneOn phi (Set.Icc A B)) :
    changes A B (s ∘ phi) ≤ changes A B s ∧
    ∀ i : ℕ, A < i → i < B → i ∉ phi '' Set.Icc A B →
      s (i - 1) = s (i + 1) → s (i + 1) ≠ s i →
      changes A B (s ∘ phi) + 2 ≤ changes A B s := by sorry

end KMeansLine
