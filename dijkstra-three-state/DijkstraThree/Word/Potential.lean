import DijkstraThree.Defs.Run
import DijkstraThree.Word.Enabled
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.Linarith

namespace DijkstraThree

/-- From a potential to a bound. Termination is not assumed: it follows, since `Psi` falls by at
least 1 per step and there are finitely many configurations. The run may stop at an illegitimate
configuration, where `Psi` could be negative; it is then extended to a legitimate one. -/
theorem run_le_potential {n : ℕ} (hn : 3 ≤ n) (Psi : Config n → ℚ)
    (hill : ∀ x y : Config n, ¬ Legit x → ¬ Legit y → Step x y → 1 + Psi y ≤ Psi x)
    (hleg : ∀ x y : Config n, ¬ Legit x → Legit y → Step x y → 1 ≤ Psi x)
    {k : ℕ} (hk : 1 ≤ k) {X : ℕ → Config n} (hX : IsRun k X) :
    (k : ℚ) ≤ Psi (X 0) := by
  have wf : WellFounded (fun a b : Config n => Psi a < Psi b) := by
    haveI : IsTrans (Config n) (fun a b => Psi a < Psi b) := ⟨fun _ _ _ => lt_trans⟩
    haveI : Std.Irrefl (fun a b : Config n => Psi a < Psi b) := ⟨fun _ => lt_irrefl _⟩
    exact Finite.wellFounded_of_trans_of_irrefl _
  have h1 : ∀ x : Config n, ¬ Legit x → 1 ≤ Psi x := by
    intro x
    induction x using wf.induction with
    | _ x ih =>
      intro hx
      obtain ⟨i, hi⟩ := exists_enabled hn x
      have hs : Step x (move x i) := ⟨i, hi, rfl⟩
      by_cases hy : Legit (move x i)
      · exact hleg _ _ hx hy hs
      · have h := hill _ _ hx hy hs
        have := ih _ (by linarith) hy
        linarith
  have h2 : ∀ t : ℕ, t < k → (t : ℚ) + Psi (X t) ≤ Psi (X 0) := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      have ha := hX t (by omega)
      have h := hill _ _ ha.1 (hX (t + 1) ht).1 ha.2
      have := ih (by omega)
      push_cast
      linarith
  obtain ⟨t, rfl⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
  have := h2 t (by omega)
  have := h1 _ (hX t (by omega)).1
  push_cast
  linarith

end DijkstraThree
