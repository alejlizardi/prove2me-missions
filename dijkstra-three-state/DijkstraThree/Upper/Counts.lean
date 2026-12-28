import DijkstraThree.Upper.WordTools

namespace DijkstraThree.Up

/-- The numbers of a word with a letter: `1 + p + q + h = N`, the range of `τ`, and `s` from the first
letter, `p` and `q`. -/
theorem up_counts (w : List Sym) (hw : 1 ≤ letters w) :
    1 + nL w + nR w + nO w = w.length ∧ 0 ≤ nL w ∧ 0 ≤ nR w ∧ 0 ≤ nO w ∧ 0 ≤ tauW w ∧ tauW w ≤ 3 ∧
      ((fst w = .L ∧ sMod w = (1 + nL w - nR w) % 3) ∨
        (fst w = .R ∧ sMod w = (-1 + nL w - nR w) % 3)) := by
  have ht : 0 ≤ tauW w ∧ tauW w ≤ 3 := by
    unfold tauW tau
    cases fst w <;> rcases s3 w with h | h | h <;> simp [h]
  obtain ⟨a, b, c⟩ := nn w
  refine ⟨up_counts' w hw, a, b, c, ht.1, ht.2, ?_⟩
  obtain ⟨k, h, hx⟩ := word_split w hw
  have hb : bal w = (fst w).sgn + nL w - nR w := by
    conv_lhs => rw [h]
    rw [bal_append, bal_holes, bal_cons, bal_eq (rest w)]; unfold nL nR; ring
  unfold sMod
  rw [hb]
  rcases hx with hx | hx
  · exact .inl ⟨hx, by rw [hx]; rfl⟩
  · exact .inr ⟨hx, by rw [hx]; rfl⟩

end DijkstraThree.Up
