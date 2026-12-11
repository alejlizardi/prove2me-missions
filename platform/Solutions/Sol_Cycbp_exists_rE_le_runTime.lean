import Definitions.Def_Cycbp_LemmaC
import Definitions.Def_FMS1_Even_Lower_StepOdd
import Definitions.Def_FMS1_Even_Lower_Present
import Definitions.Def_FMS1_Even_Lower_Ell
import Theorems.Thm_Cycbp_step_map
import Theorems.Thm_Cycbp_pd_runTime_ge
import Theorems.Thm_Cycbp_ellE_arith
import Mathlib.Tactic.LinearCombination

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

universe u v

variable {V : Type u} {W : Type v}

theorem proc_map (f : V ↪ W) (G : SimpleGraph V) (k i : ℕ) :
    proc k (G.map f) i = (proc k G i).map f := by
  induction i with
  | zero => rfl
  | succ i ih => rw [proc_succ, proc_succ, ih, step_map]

theorem runTime_map (f : V ↪ W) (G : SimpleGraph V) (k : ℕ) :
    runTime k (G.map f) = runTime k G := by
  unfold runTime
  congr 1
  ext i
  simp only [Set.mem_ofPred_eq, proc_map, (SimpleGraph.map_injective f).eq_iff]

end Cycbp

open Cycbp

theorem solution (k : ℕ) (hk : 4 ≤ k) (heven : Even k) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ G : SimpleGraph (Fin n), rE n k ≤ runTime k G := by
  refine ⟨2 * k ^ 3, fun n hn => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := ellE_arith hk heven hn
  refine ⟨(PD (ellE n k)).map (Fin.castLEEmb h2), ?_⟩
  rw [runTime_map]
  exact pd_runTime_ge hk heven h1 h3 h4
