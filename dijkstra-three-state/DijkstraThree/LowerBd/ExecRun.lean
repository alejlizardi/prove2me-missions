import DijkstraThree.LowerBd.Defs
import DijkstraThree.Defs.Run
import DijkstraThree.Word.Legit
import DijkstraThree.Word.Lift
import DijkstraThree.Word.PosWeight
import Mathlib.Tactic.Linarith

namespace DijkstraThree

/-- An execution on words is a run of the ring from any configuration with the start word, and its
number of steps is `(change of Pos) + weight`. -/
theorem low_exec_run {n : ℕ} (hn : 3 ≤ n) {W : ℤ} {w w' : List Sym} (h : Exec W w w')
    (x : Config n) (hx : word x = w) :
    ∃ (k : ℕ) (X : ℕ → Config n), IsRun k X ∧ X 0 = x ∧ word (X k) = w' ∧
      (k : ℤ) = wPos w' - wPos w + W := by
  induction h generalizing x with
  | refl w => exact ⟨0, fun _ => x, fun t ht => absurd ht (Nat.not_lt_zero t), rfl, hx, by simp⟩
  | step hw hs _ ih =>
    subst hx
    obtain ⟨y, hxy, hy⟩ := word_lift hn ⟨_, _, hs⟩
    obtain ⟨k, X, hX, h0, hk, hc⟩ := ih y hy
    refine ⟨k + 1, fun t => Nat.casesOn t x X, ?_, rfl, hk, ?_⟩
    · intro t ht
      cases t with
      | zero => exact ⟨fun hl => hw ((legit_iff_word hn x).1 hl), by simpa [h0] using hxy⟩
      | succ t => exact hX t (by omega)
    · have := pos_weight hs
      push_cast
      linarith

end DijkstraThree
