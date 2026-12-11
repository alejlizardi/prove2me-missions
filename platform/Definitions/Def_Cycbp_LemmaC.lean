import Definitions.Def_Cycbp_PathFn

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

/-! ## Lemma C0: degree-2 vertices in a graph of order exactly k -/

/-! ## The lollipop L_k on `Fin k`: vertex `j` is `p_{j+1}` -/

/-- `L_k`: the path `0 – 1 – ⋯ – (k-1)` plus the chord `0 – 2`. -/
def lollipop (k : ℕ) : SimpleGraph (Fin k) where
  Adj x y := x.val + 1 = y.val ∨ y.val + 1 = x.val ∨ (x.val = 0 ∧ y.val = 2) ∨ (x.val = 2 ∧ y.val = 0)
  symm := ⟨fun x y h => by omega⟩
  loopless := ⟨fun x h => by omega⟩

/-- `v` is adjacent exactly to `v - 1` and `v + 1` (by value). -/
def Mid {k : ℕ} (G : SimpleGraph (Fin k)) (v : Fin k) : Prop :=
  ∀ w : Fin k, G.Adj v w ↔ (w.val + 1 = v.val ∨ v.val + 1 = w.val)

/-! ## Percolation on `k` vertices around a cycle (order k is outside Lemma 3.5; proved directly) -/

section Cycle

variable {k : ℕ}

/-- The cycle vertex `s mod k`. -/
def rot (hk : 0 < k) (s : ℕ) : Fin k := ⟨s % k, Nat.mod_lt _ hk⟩

/-- `G` contains the Hamiltonian cycle `0, 1, …, k-1, 0`. -/
def Cyc (hk : 0 < k) (G : SimpleGraph (Fin k)) : Prop := ∀ s, G.Adj (rot hk s) (rot hk (s + 1))

/-- `G` contains the chord `s, s+2` (mod k). -/
def Chord (hk : 0 < k) (G : SimpleGraph (Fin k)) (s : ℕ) : Prop :=
  G.Adj (rot hk s) (rot hk (s + 2))

end Cycle

/-! ## Lemma C assembled -/

end Cycbp
