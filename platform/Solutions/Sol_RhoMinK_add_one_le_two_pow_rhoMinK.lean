import Definitions.Def_RhoMinK_Basic
import Definitions.Def_RhoMin_Defs
import Theorems.Thm_RhoMin_lower_bound
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Count
import Mathlib.Data.Nat.Log
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.List.FinRange
import Mathlib.Data.Fin.VecNotation

-- from RhoMinLean.Defs
namespace RhoMin
variable {n : ℕ}
/-- Some PC path has exactly `rho σ` vertices. -/
theorem exists_rho (σ : Equiv.Perm (Fin n)) : ∃ l, IsPC σ l ∧ l.length = rho σ :=
  Nat.findGreatest_spec (P := fun k => ∃ l, IsPC σ l ∧ l.length = k) (Nat.zero_le n)
    ⟨[], ⟨List.nodup_nil, false, trivial⟩, rfl⟩

end RhoMin

-- from RhoMinK.Rows.Q_RM_K_4.Stmt
namespace RhoMinK
/-- **Q-RM-K.4.** For every `k ≥ 2` and `n ≥ 1`: `⌈log₂(n+1)⌉ ≤ ρ_min^{(k)}(n)`,
written as `n + 1 ≤ 2 ^ ρ_min^{(k)}(n)`. -/
def Stmt_Q_RM_K_4 : Prop :=
  ∀ k n : ℕ, 2 ≤ k → 1 ≤ n → n + 1 ≤ 2 ^ rhoMinK k n

end RhoMinK

-- from RhoMinK.Rows.Q_RM_K_4.Proof
namespace RhoMinK
variable {k n : ℕ}
/-- Every PC path gives a lower bound on `rhoK`. -/
theorem le_rhoK {H : Fin k → Equiv.Perm (Fin n)} {l : List (Fin n)} (h : IsKPC H l) :
    l.length ≤ rhoK H := by
  refine Nat.le_findGreatest ?_ ⟨l.get, ?_⟩
  · simpa using h.1.length_le_card
  · rwa [List.ofFn_get]

/-- The colour of `Fin k` (`k ≥ 2`) standing for the two-colour colour `c`
(`false` = P ↦ colour `0`, `true` = V ↦ colour `1`). -/
def col (hk : 2 ≤ k) : Bool → Fin k
  | false => ⟨0, by omega⟩
  | true => ⟨1, by omega⟩

theorem col_ne (hk : 2 ≤ k) (c : Bool) : col hk (!c) ≠ col hk c := by
  cases c <;> simp [col, Fin.ext_iff]

/-- The two-colour permutation read off colours `0` and `1` of `H`. -/
def sig (hk : 2 ≤ k) (H : Fin k → Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  H (col hk true) * (H (col hk false))⁻¹

/-- An edge of colour `c` of `H_σ` is, after relabelling, an edge of colour `col c` of `H`. -/
theorem adj_map (hk : 2 ≤ k) (H : Fin k → Equiv.Perm (Fin n)) (c : Bool) (x y : Fin n)
    (h : RhoMin.Adj (sig hk H) c x y) :
    KAdj H (col hk c) ((H (col hk false)).symm x) ((H (col hk false)).symm y) := by
  cases c
  · simpa [RhoMin.Adj, RhoMin.PAdj, KAdj] using h
  · simpa [RhoMin.Adj, RhoMin.VAdj, KAdj, sig, Equiv.Perm.mul_apply, Equiv.Perm.inv_def] using h

/-- An alternating walk of `H_σ` maps to a `KAlt` walk of `H`. -/
theorem alt_map (hk : 2 ≤ k) (H : Fin k → Equiv.Perm (Fin n)) :
    ∀ (l : List (Fin n)) (c : Bool) (p : Option (Fin k)), p ≠ some (col hk c) →
      RhoMin.Alt (sig hk H) c l → KAlt H p (l.map (H (col hk false)).symm)
  | [], _, _, _, _ => trivial
  | [_], _, _, _, _ => trivial
  | x :: y :: l, c, p, hp, h => by
    refine ⟨col hk c, hp, adj_map hk H c x y h.1, ?_⟩
    have := alt_map hk H (y :: l) (!c) (some (col hk c))
      (by simpa using (col_ne hk c).symm) h.2
    simpa using this

/-- Monotonicity (M) for the pair of colours `0, 1`: `ρ(σ) ≤ ρ(H)`. -/
theorem rho_sig_le (hk : 2 ≤ k) (H : Fin k → Equiv.Perm (Fin n)) :
    RhoMin.rho (sig hk H) ≤ rhoK H := by
  obtain ⟨l, ⟨hnd, c, ha⟩, hlen⟩ := RhoMin.exists_rho (sig hk H)
  have hK : IsKPC H (l.map (H (col hk false)).symm) :=
    ⟨hnd.map (H (col hk false)).symm.injective, alt_map hk H l c none (by simp) ha⟩
  simpa [hlen] using le_rhoK hK

theorem q_rm_k_4 : Stmt_Q_RM_K_4 := by
  intro k n hk hn
  obtain ⟨H, -, hH⟩ :=
    Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := Fin k → Equiv.Perm (Fin n))) rhoK
  rw [rhoMinK, hH]
  exact (RhoMin.lower_bound hn (sig hk H)).trans
    (Nat.pow_le_pow_right (by norm_num) (rho_sig_le hk H))

end RhoMinK

open RhoMinK in
theorem solution (k n : ℕ) (hk : 2 ≤ k) (hn : 1 ≤ n) :
    n + 1 ≤ 2 ^ rhoMinK k n :=
  q_rm_k_4 k n hk hn
