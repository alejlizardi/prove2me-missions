import Definitions.Def_FMS1_StepBridge
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

namespace FMS1

open SimpleGraph

namespace StepBridge

variable {V : Type*}

theorem pathAround {k : ℕ} (hk : 3 ≤ k) {G G' : SimpleGraph V} (c : ℕ → V)
    (hinj : ∀ i j, i < k → j < k → c i = c j → i = j)
    (hadj : ∀ i j, i < k → j < k → CAdj k i j → G'.Adj (c i) (c j)) {a b : ℕ} (ha : a < k)
    (hb : b < k) (hab : b = a + 1 ∨ (b = 0 ∧ a + 1 = k))
    (hnew : ∀ u v, G'.Adj u v → ¬ G.Adj u v → (u = c a ∧ v = c b) ∨ (u = c b ∧ v = c a)) :
    Cycbp.HasKPath G k (c b) (c a) := by sorry

variable [Fintype V] {W : Type*}

end StepBridge

open StepBridge

end FMS1
