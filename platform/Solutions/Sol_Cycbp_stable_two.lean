import Definitions.Def_Cycbp_CyclePend
import Theorems.Thm_Cycbp_mv_two_up
import Theorems.Thm_Cycbp_mv_two_down

open Cycbp
universe u

theorem solution {V : Type u} {k : ℕ} (hk : 0 < k) (hk4 : 4 ≤ k) (heven : Even k)
    {S : SimpleGraph V} (hst : step k S = S) {c : Fin k → V} (hc : Function.Injective c)
    (hcyc : CycOf hk c S) {x : V} (hx : Off c x) {j i : ℤ} (hxj : S.Adj x (cyc hk c j))
    (hij : Even (i - j)) : S.Adj x (cyc hk c i) := by
  have key : ∀ m : ℤ, S.Adj x (cyc hk c (j + 2 * m)) := by
    intro m
    induction m using Int.induction_on with
    | zero => simpa using hxj
    | succ n ih =>
      have := mv_two_up hk hc hcyc (by omega) hx ih
      rw [hst] at this
      rwa [show j + 2 * ((n : ℤ) + 1) = j + 2 * (n : ℤ) + 2 by ring]
    | pred n ih =>
      have := mv_two_down hk hc hcyc (by omega) hx ih
      rw [hst] at this
      rwa [show j + 2 * (-(n : ℤ) - 1) = j + 2 * -(n : ℤ) - 2 by ring]
  obtain ⟨m, hm⟩ := hij
  have := key m
  rwa [show j + 2 * m = i by omega] at this
