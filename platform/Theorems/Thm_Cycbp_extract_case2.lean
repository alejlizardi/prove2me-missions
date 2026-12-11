import Definitions.Def_Cycbp_Extract

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

universe u

variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {k : ℕ}

section Core

variable (hk5 : 5 ≤ k) {x y : V} {d : ℕ} {p : ℕ → V} (hP : IsPathFn G (d + 1) p x y)
  (hd : d + 2 ≤ k) {q : ℕ → V} {a b : V} (hQ : IsPathFn G k q a b)

include hk5 hP hd hQ

theorem extract_case2 (hko : k % 2 = 1) (h1 : (pset (d + 1) p ∩ pset k q).card ≤ 1)
    (hreach : G.Reachable x a) : ∃ M W, Extracted G k x y M W := by sorry

end Core

end Cycbp
