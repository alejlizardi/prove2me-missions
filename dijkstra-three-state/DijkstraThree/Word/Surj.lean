import DijkstraThree.Word.PosWeight

namespace DijkstraThree

theorem symOf_sgn (a : Sym) : symOf ((a.sgn : ℤ) : ZMod 3) = a := by
  cases a <;> decide

/-- Every list of length `n - 1` is the word of a configuration. -/
theorem word_surj {n : ℕ} (w : List Sym) (hw : w.length + 1 = n) :
    ∃ x : Config n, word x = w := by
  subst hw
  refine ⟨fun i => ((bal (w.take i.val) : ℤ) : ZMod 3), ?_⟩
  apply List.ext_getElem
  · simp [word]
  · intro j h1 h2
    have e : bal (w.take (j + 1)) = bal (w.take j) + (w[j]).sgn := by
      rw [List.take_add_one, List.getElem?_eq_getElem h2, bal_append]
      simp [bal]
    simp only [word, List.getElem_map, List.getElem_range, cell]
    rw [dif_pos (by omega), dif_pos (by omega), e]
    push_cast
    rw [add_sub_cancel_left, symOf_sgn]

end DijkstraThree
