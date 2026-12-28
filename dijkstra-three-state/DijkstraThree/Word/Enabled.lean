import DijkstraThree.Word.Legit

namespace DijkstraThree

/-- Some machine is always enabled. -/
theorem exists_enabled {n : ℕ} (hn : 3 ≤ n) (x : Config n) : ∃ i : Fin n, Enabled x i := by
  have h : 0 < (Finset.univ.filter fun i : Fin n => Enabled x i).card := by
    rw [card_enabled hn, enCount_eq]
    rcases Nat.eq_zero_or_pos (enLow (word x)) with h0 | h0
    · rw [(enTop_of_enLow _ (word_ne_nil hn x) h0).1]; omega
    · omega
  obtain ⟨i, hi⟩ := Finset.card_pos.1 h
  exact ⟨i, (Finset.mem_filter.1 hi).2⟩

end DijkstraThree
