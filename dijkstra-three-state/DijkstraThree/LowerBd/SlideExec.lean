import DijkstraThree.LowerBd.Tools

namespace DijkstraThree

theorem move_letters {w w' : List Sym} (h : WStepE .move 0 w w') : letters w' = letters w := by
  cases h <;> simp only [letters_append, letters_L, letters_R, letters_O]

theorem move_noR {w w' : List Sym} (h : WStepE .move 0 w w') (hR : Sym.R ∉ w) : Sym.R ∉ w' := by
  cases h <;> simp_all

theorem move_snoc {w w' : List Sym} (h : WStepE .move 0 w w') :
    WStepE .move 0 (w ++ [.O]) (w' ++ [.O]) := by
  cases h with
  | moveR u v => simpa using WStepE.moveR u (v ++ [.O])
  | moveL u v => simpa using WStepE.moveL u (v ++ [.O])

/-- Moves keep the letters, so a slide is an execution of weight 0 if the word has at least three
letters. Two letters are enough if there is no `R`, or if a hole stays at the right end. -/
theorem low_slide_exec {w w' : List Sym} (h : Slide w w') :
    (3 ≤ letters w → Exec 0 w w') ∧
    (2 ≤ letters w → Sym.R ∉ w → Exec 0 w w') ∧
    (2 ≤ letters w → Exec 0 (w ++ [.O]) (w' ++ [.O])) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨fun _ => .refl _, fun _ _ => .refl _, fun _ => .refl _⟩
  | head hs _ ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [move_letters hs] at h1 h2 h3
    refine ⟨fun h => ?_, fun h hR => ?_, fun h => ?_⟩
    · simpa using Exec.step (not_legitW_three h) hs (h1 h)
    · simpa using Exec.step (not_legitW_noR h hR) hs (h2 h (move_noR hs hR))
    · simpa using Exec.step (not_legitW_O h) (move_snoc hs) (h3 h)

end DijkstraThree
