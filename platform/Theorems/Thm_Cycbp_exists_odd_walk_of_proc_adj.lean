import Definitions.Def_Cycbp_Basic

namespace Cycbp

open SimpleGraph

universe u

theorem exists_odd_walk_of_proc_adj {V : Type u} {k : ℕ} (heven : Even k) (G : SimpleGraph V)
    (i : ℕ) (x y : V) (h : (proc k G i).Adj x y) : ∃ w : G.Walk x y, Odd w.length := by sorry

end Cycbp
