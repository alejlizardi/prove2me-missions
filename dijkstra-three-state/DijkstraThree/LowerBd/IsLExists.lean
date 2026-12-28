import DijkstraThree.Defs.Exact
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Data.Int.Interval

namespace DijkstraThree

/-- The maximum `L(n)` exists for `n ≥ 9`: there are finitely many admissible `a`, and at least
one. -/
theorem low_isL_exists (n : ℕ) (hn : 9 ≤ n) : ∃ l : ℚ, IsL n l := by
  have hf : (admissible n).Finite := (Set.finite_Icc (0 : ℤ) n).subset fun a ha =>
    ⟨ha.1, by have := ha.1; have := ha.2.1; omega⟩
  have hne : (admissible n).Nonempty :=
    ⟨(2 * ((n : ℤ) - 1)) % 3, by omega, by omega, by unfold Int.ModEq; omega⟩
  obtain ⟨a, ha, hm⟩ := Set.exists_max_image _ (F n) hf hne
  exact ⟨F n a, ⟨a, ha, rfl⟩, by rintro _ ⟨b, hb, rfl⟩; exact hm b hb⟩

end DijkstraThree
