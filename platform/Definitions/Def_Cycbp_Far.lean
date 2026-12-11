import Definitions.Def_Cycbp_CyclePend
import Definitions.Def_Cycbp_PathRound

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

universe u

variable {V : Type u} {k : ℕ}

/-! ## Lemma "difference 3" and Lemma "an ordering" -/

/-- The ordering of `0, …, N-1` of Lemma "an ordering": first the integers `≡ 0, 1 (mod 4)` upwards,
then those `≡ 2, 3 (mod 4)` downwards. -/
def ordI (N t : ℕ) : ℕ :=
  if t < (N + 1) / 2 then 2 * t - t % 2 else 2 * (N - 1 - t) + 2 - (N - 1 - t) % 2

/-! ## Lemma "short paths" -/

/-! ## Theorem "far pairs" -/

end Cycbp
