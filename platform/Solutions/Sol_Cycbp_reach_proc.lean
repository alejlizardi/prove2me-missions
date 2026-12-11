import Definitions.Def_Cycbp_Extract
import Definitions.Def_Cycbp_Far

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem proc_succ (k : ℕ) (G : SimpleGraph V) (i : ℕ) :
    proc k G (i + 1) = step k (proc k G i) :=
  Function.iterate_succ_apply' _ _ _

end Cycbp

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false

universe u

variable {V : Type u} {k : ℕ}

/-- A walk of `H` whose edges join `G`-reachable vertices joins `G`-reachable vertices. -/
theorem reach_of_walk {G H : SimpleGraph V} (hH : ∀ a b, H.Adj a b → G.Reachable a b) {a b : V}
    (w : H.Walk a b) : G.Reachable a b := by
  induction w with
  | nil => exact Reachable.refl _
  | cons h w ih => exact (hH _ _ h).trans ih

end Cycbp

open Cycbp
open SimpleGraph
set_option linter.unusedSimpArgs false
universe u
variable {V : Type u} {k : ℕ}

/-- **(Comp), part 1.** The process never joins two components. -/
theorem solution (G : SimpleGraph V) : ∀ i a b, (proc k G i).Adj a b → G.Reachable a b := by
  intro i
  induction i with
  | zero => intro a b h; exact (show G.Adj a b from h).reachable
  | succ i ih =>
    intro a b h
    rw [proc_succ] at h
    rcases h with h | ⟨-, w, -, -⟩
    · exact ih a b h
    · exact reach_of_walk ih w
