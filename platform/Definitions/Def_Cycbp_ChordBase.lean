import Definitions.Def_Cycbp_PathFn

namespace Cycbp

set_option linter.unusedSimpArgs false

open SimpleGraph

universe u

/-! ## Monotonicity in the graph, (Mono) -/

/-! ## Integer coordinates on `Fin k` -/

section Coord

variable {k : ℕ}

/-- The cycle vertex `c_x`, `x` read modulo `k`. -/
def cv (hk : 0 < k) (x : ℤ) : Fin k :=
  ⟨(x % (k : ℤ)).toNat, by
    have h1 := Int.emod_nonneg x (show (k : ℤ) ≠ 0 by omega)
    have h2 := Int.emod_lt_of_pos x (show (0 : ℤ) < k by omega)
    omega⟩

theorem cv_val (hk : 0 < k) (x : ℤ) : ((cv hk x).val : ℤ) = x % k := by
  have h1 := Int.emod_nonneg x (show (k : ℤ) ≠ 0 by omega)
  simp only [cv]
  omega

end Coord

/-! ## Certificates from blocks -/

/-- A block: the run `s, s ± 1, …` of `len` cycle vertices, upwards if `up`. -/
structure Blk where
  s : ℤ
  up : Bool
  len : ℕ

namespace Blk

def val (b : Blk) (u : ℕ) : ℤ := if b.up then b.s + u else b.s - u
def last (b : Blk) : ℤ := b.val (b.len - 1)
def lo (b : Blk) : ℤ := if b.up then b.s else b.s - ((b.len : ℤ) - 1)
def hi (b : Blk) : ℤ := if b.up then b.s + ((b.len : ℤ) - 1) else b.s

end Blk

/-- Disjoint blocks (as intervals). -/
def Disj (b b' : Blk) : Prop := b.hi < b'.lo ∨ b'.hi < b.lo

/-- The vertex at position `t` of the concatenated blocks. -/
def bval : List Blk → ℕ → ℤ
  | [], _ => 0
  | b :: bs, t => if t < b.len then b.val t else bval bs (t - b.len)

def btot : List Blk → ℕ
  | [] => 0
  | b :: bs => b.len + btot bs

/-- The last vertex of the last block. -/
def blast : List Blk → ℤ
  | [] => 0
  | [b] => b.last
  | _ :: b :: bs => blast (b :: bs)

/-! ## The graph J(k,j) -/

section J

variable {k : ℕ}

/-- `J(k,j)` on `Fin k`: the cycle `0, 1, …, k-1, 0` and the chord `0 j`. -/
def Jg (k j : ℕ) : SimpleGraph (Fin k) where
  Adj u v := u ≠ v ∧ (((v.val : ℤ) - u.val) % k = 1 ∨ ((u.val : ℤ) - v.val) % k = 1 ∨
    (u.val = 0 ∧ v.val = j) ∨ (u.val = j ∧ v.val = 0))
  symm := ⟨fun u v h => ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun u h => h.1 rfl⟩

/-- `J_i`, the graph after `i` rounds on `J(k,j)`. -/
abbrev JJ (k j i : ℕ) : SimpleGraph (Fin k) := proc k (Jg k j) i

/-- The symmetry `σ : c_x ↦ c_{j-x}` of `J(k,j)`. -/
def sigF (hk : 0 < k) (j : ℕ) (u : Fin k) : Fin k := cv hk ((j : ℤ) - u.val)

theorem sigF_val (hk : 0 < k) (j : ℕ) (u : Fin k) :
    ((sigF hk j u).val : ℤ) = ((j : ℤ) - u.val) % k := cv_val hk _

theorem sigF_sigF (hk : 0 < k) (j : ℕ) (u : Fin k) : sigF hk j (sigF hk j u) = u := by
  apply Fin.ext
  have h : ((sigF hk j (sigF hk j u)).val : ℤ) = u.val := by
    rw [sigF_val, sigF_val, Int.sub_emod, Int.emod_emod_of_dvd _ (dvd_refl _), ← Int.sub_emod,
      show (j : ℤ) - ((j : ℤ) - u.val) = u.val by ring]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  exact_mod_cast h

theorem sigF_inj (hk : 0 < k) (j : ℕ) : Function.Injective (sigF hk j) := by
  intro u v h
  rw [← sigF_sigF hk j u, ← sigF_sigF hk j v, h]

def sig (hk : 0 < k) (j : ℕ) : Fin k ↪ Fin k := ⟨sigF hk j, sigF_inj hk j⟩

end J

/-! ## Using certificates on `J_i` -/

end Cycbp
