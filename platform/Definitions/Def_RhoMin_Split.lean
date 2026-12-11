import Definitions.Def_RhoMin_Defs
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.FinRange
import Mathlib.Data.Finset.Lattice.Fold

namespace RhoMin

variable {n : ℕ}

/-- `(v, b)` is a vertex of G^t: every V-copy; P-copies of `v ∉ {0, t}`. -/
def Ok (t : Fin n) (p : Fin n × Bool) : Prop := p.2 = true ∨ (p.1.val ≠ 0 ∧ p.1 ≠ t)

instance (t : Fin n) : DecidablePred (Ok t) := fun p => by unfold Ok; infer_instance

/-- The vertex type of G^t. -/
abbrev SV (t : Fin n) := {p : Fin n × Bool // Ok t p}

/-- Adjacency of G^t on copies: rung, V-line edge, P-line edge. -/
def GAdj (σ : Equiv.Perm (Fin n)) (t : Fin n) (x y : Fin n × Bool) : Prop :=
  (x.1 = y.1 ∧ x.2 ≠ y.2) ∨
  (x.2 = true ∧ y.2 = true ∧ VAdj σ x.1 y.1) ∨
  (PAdj x.1 y.1 ∧ (x.2 = false ∨ x.1 = t) ∧ (y.2 = false ∨ y.1 = t))

theorem PAdj.symm {u v : Fin n} (h : PAdj u v) : PAdj v u := by unfold PAdj at *; omega
theorem VAdj.symm {σ : Equiv.Perm (Fin n)} {u v : Fin n} (h : VAdj σ u v) : VAdj σ v u := by
  unfold VAdj at *; omega
theorem PAdj.ne {u v : Fin n} (h : PAdj u v) : u ≠ v := by
  rintro rfl; unfold PAdj at h; omega
theorem VAdj.ne {σ : Equiv.Perm (Fin n)} {u v : Fin n} (h : VAdj σ u v) : u ≠ v := by
  rintro rfl; unfold VAdj at h; omega

/-- The split graph G^t. -/
def Gt (σ : Equiv.Perm (Fin n)) (t : Fin n) : SimpleGraph (SV t) where
  Adj x y := GAdj σ t x.1 y.1
  symm := ⟨fun x y h => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h1.symm, Ne.symm h2⟩
    · exact Or.inr (Or.inl ⟨h2, h1, h3.symm⟩)
    · exact Or.inr (Or.inr ⟨h1.symm, h3, h2⟩)⟩
  loopless := ⟨fun x h => by
    rcases h with ⟨_, h2⟩ | ⟨_, _, h3⟩ | ⟨h1, _, _⟩
    · exact h2 rfl
    · exact h3.ne rfl
    · exact h1.ne rfl⟩
end RhoMin
