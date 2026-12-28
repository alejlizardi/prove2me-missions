import DijkstraThree.Word.PosWeight

namespace DijkstraThree

/-- A step keeps the length. `B` adds 1 to `s`, after `E` or `F` it is 1, and all other events
keep it. -/
theorem step_length_sMod {e : Event} {W : ℤ} {w w' : List Sym} (h : WStepE e W w w') :
    w'.length = w.length ∧
      sMod w' = (match e with
        | .B => (sMod w + 1) % 3
        | .E => 1
        | .F => 1
        | _ => sMod w) := by
  cases h with
  | E u h =>
    refine ⟨by simp, ?_⟩
    change sMod _ = 1
    simp only [sMod, bal_append, bal_cons, bal_nil, Sym.sgn] at h ⊢
    omega
  | F u h =>
    refine ⟨by simp, ?_⟩
    change sMod _ = 1
    simp only [sMod, bal_append, bal_cons, bal_nil, Sym.sgn] at h ⊢
    omega
  | _ =>
    refine ⟨by simp, ?_⟩
    simp only [sMod, bal_append, bal_cons, Sym.sgn]
    omega

end DijkstraThree
