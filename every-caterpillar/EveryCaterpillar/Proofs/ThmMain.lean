import Mathlib.Combinatorics.SimpleGraph.Maps
import FMS1.Defs.MaxRunningTime
import EveryCaterpillar.Defs.S12
import EveryCaterpillar.Defs.Caterpillar
import EveryCaterpillar.Defs.Conj1
import EveryCaterpillar.Proofs.LemS12
import EveryCaterpillar.Proofs.CorCaterpillar

namespace EveryCaterpillar

open SimpleGraph

theorem thm_main :
    (∀ n : ℕ, 7 ≤ n → FMS1.maxRunningTime S12 n ≤ 3) ∧
    (∀ n : ℕ, 7 ≤ n → ∀ f : Fin 5 ↪ Fin n,
      (∀ w : Fin n, w ∉ Set.range f →
        (FMS1.hProcess S12 (S12.map f) 1).Adj (f 0) w ∧
        (FMS1.hProcess S12 (S12.map f) 1).Adj (f 1) w) ∧
      FMS1.hProcess S12 (S12.map f) 2 = ⊤) ∧
    (∀ n : ℕ, 7 ≤ n → FMS1.maxRunningTime S12 n ≤ 4) ∧
    (∀ (W : Type*) [Fintype W] (T : SimpleGraph W), IsCaterpillar T → Conj1AtTwoT T) := by
  exact ⟨fun n hn => (lem_s12 n hn).1, fun n hn => (lem_s12 n hn).2,
    fun n hn => (lem_s12 n hn).1.trans (by norm_num), fun _ _ T hT => cor_caterpillar T hT⟩

end EveryCaterpillar
