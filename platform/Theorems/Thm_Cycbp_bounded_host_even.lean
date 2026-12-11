import Definitions.Def_Cycbp_PathFn
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem bounded_host_even [Fintype V] {k : ℕ} (hk : 6 ≤ k) (heven : Even k) {H : SimpleGraph V}
    (hconn : H.Connected) {R : ℕ → V} {a b : V} (hR : IsPathFn H k R a b) {ρ : ℕ} (hρ3 : 3 ≤ ρ)
    (hρ : 8 ≤ k → max (k / 4 + 2) ((k / 4 + 1) / 2 + 3) ≤ ρ)
    (hcard : k + 1 ≤ Fintype.card V)
    (hcard' : Fintype.card V ≤ (k - 1) ^ (ρ - 2) * (((k - 1) ^ 2 + 4 * (k - 1) - 3) / 2) + 1) :
    (∀ c : H.Coloring Bool, ∀ x y, c x ≠ c y → (proc k H ρ).Adj x y) ∧
      (¬ H.Colorable 2 → proc k H (ρ + 1) = ⊤) := by sorry

end Cycbp
