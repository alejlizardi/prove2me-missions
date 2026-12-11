import Definitions.Def_Cycbp_ChordP

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

universe u

variable {V : Type u} {k : ℕ}

/-- The cycle vertex `c_x`. -/
def cyc (hk : 0 < k) (c : Fin k → V) (x : ℤ) : V := c (cv hk x)

/-- `G` contains the `k`-cycle `c_0 c_1 ⋯ c_{k-1} c_0`. -/
def CycOf (hk : 0 < k) (c : Fin k → V) (G : SimpleGraph V) : Prop :=
  ∀ x : ℤ, G.Adj (cyc hk c x) (cyc hk c (x + 1))

/-- `u` is off the cycle. -/
def Off (c : Fin k → V) (u : V) : Prop := ∀ i, c i ≠ u

section Cyc

variable (hk : 0 < k) {c : Fin k → V} (hc : Function.Injective c)

/-! ## The four moves -/

variable {G : SimpleGraph V} (hcyc : CycOf hk c G)
include hc hcyc

end Cyc

/-! ## The two-step walk -/

/-- `β ≢ ±1 (mod k)`, for `-2k ≤ β < 2k`. -/
def NotPM1 (k : ℕ) (β : ℤ) : Prop :=
  β ≠ 1 - 2 * k ∧ β ≠ 1 - k ∧ β ≠ 1 ∧ β ≠ 1 + k ∧ β ≠ -1 - k ∧ β ≠ -1 ∧ β ≠ k - 1 ∧ β ≠ 2 * k - 1

section Walk

variable (hk : 0 < k) {c : Fin k → V} (hc : Function.Injective c) {H : SimpleGraph V}
  (hcyc : CycOf hk c H)
include hc hcyc

/-! ## Theorem "a cycle with a vertex attached" -/

omit hc hcyc in
/-- Landing data: a path `x = a_0, …, a_ℓ = c_s` with `a_0, …, a_{ℓ-1}` off `C`, `1 ≤ ℓ ≤ k-3`. -/
def Land (x : V) (ℓ : ℕ) (s : ℤ) : Prop :=
  1 ≤ ℓ ∧ ℓ + 3 ≤ k ∧ ∃ a : ℕ → V, IsPathFn H (ℓ + 1) a x (cyc hk c s) ∧ ∀ t, t < ℓ → Off c (a t)

end Walk

end Cycbp
