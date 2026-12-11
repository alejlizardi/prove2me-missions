import Definitions.Def_Cycbp_Basic

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u} {G : SimpleGraph V}

/-- `f 0, …, f (k-1)` is a simple path in `G` from `x` to `y` (on `k ≥ 1` vertices). -/
structure IsPathFn (G : SimpleGraph V) (k : ℕ) (f : ℕ → V) (x y : V) : Prop where
  pos : 0 < k
  start : f 0 = x
  stop : f (k - 1) = y
  adj : ∀ i, i + 1 < k → G.Adj (f i) (f (i + 1))
  inj : ∀ i j, i < k → j < k → f i = f j → i = j

end Cycbp
