import DijkstraThree.Upper.WordTools

namespace DijkstraThree.Up

theorem mem_marks (v : List Sym) (k : ℤ) (m : ℤ × ℤ) : m ∈ marks k v ↔ IsMark v (m.1 - k) m.2 := by
  obtain ⟨i, z⟩ := m
  induction v generalizing k with
  | nil => simp [marks, isMark_nil]
  | cons a v ih =>
    cases a
    · simp only [marks, isMark_O, ih]
    · simp only [marks, isMark_L, ih]
    · simp only [marks, isMark_R, List.mem_cons, ih, Prod.mk.injEq]
      rw [show i - (k + 1) = i - k - 1 by ring]
      have : i = k + 1 ↔ i - k = 1 := by constructor <;> intro h <;> linarith
      rw [this]

theorem mem_zetas (w : List Sym) (ζ : ℤ) : ζ ∈ zetas w ↔ IsZeta w ζ := by
  unfold zetas IsZeta
  simp only [List.mem_cons, List.mem_map, mem_marks, sub_zero, Prod.exists]
  constructor
  · rintro (h | ⟨i, z, h, rfl⟩)
    · exact .inl h
    · exact .inr ⟨i, z, h, rfl⟩
  · rintro (h | ⟨i, z, h, rfl⟩)
    · exact .inl h
    · exact .inr ⟨i, z, h, rfl⟩

theorem foldr_min_le (l : List ℚ) (d r : ℚ) : l.foldr min d ≤ r ↔ d ≤ r ∨ ∃ x ∈ l, x ≤ r := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.foldr_cons, min_le_iff, ih, List.mem_cons, exists_eq_or_imp]; tauto

/-- `FMin ≤ r` says that `G ≤ r` at some mark. This joins the marks as splittings (`IsZeta`) with the
list used to compute the minimum. -/
theorem up_fMin_le_iff (G : ℤ → ℤ → ℤ → ℤ → ℚ) (w : List Sym) (r : ℚ) :
    FMin G w ≤ r ↔ ∃ ζ2 : ℤ, IsZeta w ζ2 ∧ G (tauW w) (nR w) (nO w) ζ2 ≤ r := by
  unfold FMin
  rw [foldr_min_le]
  simp only [List.mem_map, exists_exists_and_eq_and, mem_zetas]
  constructor
  · rintro (h | h)
    · exact ⟨_, .inl rfl, h⟩
    · exact h
  · exact .inr

end DijkstraThree.Up
