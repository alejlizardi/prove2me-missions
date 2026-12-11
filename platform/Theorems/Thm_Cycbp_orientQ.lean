import Definitions.Def_Cycbp_Extract

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

universe u

variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {k : ℕ}

theorem orientQ {q : ℕ → V} {a b : V} (hQ : IsPathFn G k q a b) {iw : ℕ} (hiw : iw < k) :
    ∃ (qq : ℕ → V) (L : ℕ), qq 0 = q iw ∧ k ≤ 2 * L + 1 ∧ L + 1 ≤ k ∧
      (∀ s, s < L → G.Adj (qq s) (qq (s + 1))) ∧
      (∀ s₁ s₂, s₁ ≤ L → s₂ ≤ L → qq s₁ = qq s₂ → s₁ = s₂) ∧
      (∀ s, s ≤ L → ∃ i, i < k ∧ qq s = q i) := by sorry

end Cycbp
