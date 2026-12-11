/-
# ρ(σ): longest properly coloured path in the union of two Hamiltonian paths — definitions

Object: `Rho_Min_Lower_Bound/README.md`, header "The object".

* `PAdj u v`      : P-edge (position path): `{i, i+1}`.
* `VAdj σ u v`    : V-edge (value path): `{σ⁻¹ w, σ⁻¹ (w+1)}`, i.e. `σ u`, `σ v` are consecutive values.
* `Adj σ c`       : the edges of colour `c` (`false` = P, `true` = V).
* `Alt σ c l`     : consecutive vertices of the list `l` are adjacent, the first step in colour `c`,
                    and the colours alternate (`c, !c, c, …`).
* `IsPC σ l`      : `l` is a PC path: no repeated vertex and `Alt σ c l` for some first colour `c`.
                    (A doubled pair is usable in either colour: `Alt` only asks for an edge of the
                    colour the alternation prescribes at that step.)
* `rho σ`         : ρ(σ), the largest number of vertices of a PC path.
* `rhoMin n`      : ρ_min(n), the minimum of ρ over `Equiv.Perm (Fin n)`.

`pcs σ k` enumerates the pairs `(c, l)` with `Alt σ c l`, `l.Nodup`, `|l| = k` (`mem_pcs`); it makes
`rho` computable, so `#eval rho σ` is the definition itself, not a separate program.
-/
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.FinRange
import Mathlib.Data.Finset.Lattice.Fold

namespace RhoMin

variable {n : ℕ}

/-- P-edge: consecutive positions. -/
def PAdj (u v : Fin n) : Prop := u.val + 1 = v.val ∨ v.val + 1 = u.val

/-- V-edge: consecutive values, i.e. `{u, v} = {σ⁻¹ w, σ⁻¹ (w + 1)}` for some `w`. -/
def VAdj (σ : Equiv.Perm (Fin n)) (u v : Fin n) : Prop :=
  (σ u).val + 1 = (σ v).val ∨ (σ v).val + 1 = (σ u).val

/-- Edges of colour `c`: `false` = P (position path), `true` = V (value path). -/
def Adj (σ : Equiv.Perm (Fin n)) : Bool → Fin n → Fin n → Prop
  | false => PAdj
  | true => VAdj σ

instance (u v : Fin n) : Decidable (PAdj u v) := by unfold PAdj; infer_instance
instance (σ : Equiv.Perm (Fin n)) (u v : Fin n) : Decidable (VAdj σ u v) := by
  unfold VAdj; infer_instance
instance (σ : Equiv.Perm (Fin n)) (c : Bool) (u v : Fin n) : Decidable (Adj σ c u v) := by
  cases c <;> unfold Adj <;> infer_instance

/-- `Alt σ c l`: the steps of `l` are edges of colours `c, !c, c, …`. -/
def Alt (σ : Equiv.Perm (Fin n)) : Bool → List (Fin n) → Prop
  | _, [] => True
  | _, [_] => True
  | c, u :: v :: l => Adj σ c u v ∧ Alt σ (!c) (v :: l)

/-- A PC (properly coloured) path: distinct vertices, consecutive ones adjacent, colours alternating. -/
def IsPC (σ : Equiv.Perm (Fin n)) (l : List (Fin n)) : Prop := l.Nodup ∧ ∃ c, Alt σ c l

/-- Enumeration of all `(c, l)` with `Alt σ c l`, `l.Nodup`, `l.length = k` (paths grown at the head). -/
def pcs (σ : Equiv.Perm (Fin n)) : ℕ → List (Bool × List (Fin n))
  | 0 => [(false, []), (true, [])]
  | 1 => (List.finRange n).flatMap fun v => [(false, [v]), (true, [v])]
  | k + 2 => (pcs σ (k + 1)).flatMap fun p =>
      match p.2 with
      | [] => []
      | v :: _ => ((List.finRange n).filter fun u => decide (u ∉ p.2 ∧ Adj σ (!p.1) u v)).map
          fun u => (!p.1, u :: p.2)

theorem mem_pcs (σ : Equiv.Perm (Fin n)) :
    ∀ k c l, (c, l) ∈ pcs σ k ↔ Alt σ c l ∧ l.Nodup ∧ l.length = k
  | 0, c, l => by
    cases c <;> cases l <;> simp [pcs, Alt]
  | 1, c, l => by
    rcases l with _ | ⟨v, _ | ⟨w, l⟩⟩ <;> cases c <;> simp [pcs, Alt]
  | k + 2, c, l => by
    constructor
    · intro h
      simp only [pcs, List.mem_flatMap] at h
      obtain ⟨⟨c0, l0⟩, h0, h1⟩ := h
      rw [mem_pcs σ (k + 1)] at h0
      obtain ⟨ha, hnd, hlen⟩ := h0
      rcases l0 with _ | ⟨v, rest⟩
      · simp at hlen
      · simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and,
          decide_eq_true_eq] at h1
        obtain ⟨u, ⟨hu, hadj⟩, he⟩ := h1
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        refine ⟨⟨hadj, by simpa using ha⟩, List.nodup_cons.2 ⟨hu, hnd⟩, by simp at hlen ⊢; omega⟩
    · rintro ⟨ha, hnd, hlen⟩
      rcases l with _ | ⟨u, _ | ⟨v, rest⟩⟩
      · simp at hlen
      · simp at hlen
      · simp only [pcs, List.mem_flatMap]
        refine ⟨(!c, v :: rest), ?_, ?_⟩
        · rw [mem_pcs σ (k + 1)]
          exact ⟨ha.2, (List.nodup_cons.1 hnd).2, by simp at hlen ⊢; omega⟩
        · simp only [Bool.not_not, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
            decide_eq_true_eq]
          exact ⟨u, ⟨(List.nodup_cons.1 hnd).1, ha.1⟩, rfl⟩

theorem exists_pc_iff (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    (∃ l, IsPC σ l ∧ l.length = k) ↔ pcs σ k ≠ [] := by
  constructor
  · rintro ⟨l, ⟨hnd, c, ha⟩, hlen⟩ h
    have := (mem_pcs σ k c l).2 ⟨ha, hnd, hlen⟩
    simp [h] at this
  · intro h
    obtain ⟨⟨c, l⟩, hm⟩ := List.exists_mem_of_ne_nil _ h
    obtain ⟨ha, hnd, hlen⟩ := (mem_pcs σ k c l).1 hm
    exact ⟨l, ⟨hnd, c, ha⟩, hlen⟩

instance (σ : Equiv.Perm (Fin n)) : DecidablePred (fun k => ∃ l, IsPC σ l ∧ l.length = k) :=
  fun k => decidable_of_iff _ (exists_pc_iff σ k).symm

/-- ρ(σ): the largest number of vertices of a PC path of H_σ. -/
def rho (σ : Equiv.Perm (Fin n)) : ℕ :=
  Nat.findGreatest (fun k => ∃ l, IsPC σ l ∧ l.length = k) n

/-- ρ_min(n): the minimum of ρ over all permutations of `Fin n`. -/
def rhoMin (n : ℕ) : ℕ :=
  (Finset.univ : Finset (Equiv.Perm (Fin n))).inf' Finset.univ_nonempty rho

theorem IsPC.length_le {σ : Equiv.Perm (Fin n)} {l : List (Fin n)} (h : IsPC σ l) :
    l.length ≤ n := by
  simpa using h.1.length_le_card

/-- Every PC path has at most `rho σ` vertices. -/
theorem le_rho {σ : Equiv.Perm (Fin n)} {l : List (Fin n)} (h : IsPC σ l) : l.length ≤ rho σ :=
  Nat.le_findGreatest h.length_le ⟨l, h, rfl⟩

/-- Some PC path has exactly `rho σ` vertices. -/
theorem exists_rho (σ : Equiv.Perm (Fin n)) : ∃ l, IsPC σ l ∧ l.length = rho σ :=
  Nat.findGreatest_spec (P := fun k => ∃ l, IsPC σ l ∧ l.length = k) (Nat.zero_le n)
    ⟨[], ⟨List.nodup_nil, false, trivial⟩, rfl⟩

theorem rho_le (σ : Equiv.Perm (Fin n)) : rho σ ≤ n := Nat.findGreatest_le n

theorem rhoMin_le (σ : Equiv.Perm (Fin n)) : rhoMin n ≤ rho σ :=
  Finset.inf'_le _ (Finset.mem_univ σ)

theorem exists_rhoMin (n : ℕ) : ∃ σ : Equiv.Perm (Fin n), rho σ = rhoMin n := by
  obtain ⟨σ, -, h⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := Equiv.Perm (Fin n))) rho
  exact ⟨σ, h.symm⟩

end RhoMin
