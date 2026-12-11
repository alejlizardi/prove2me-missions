/-
# Theorem LOG from reach (REACH §4.1)

If from a vertex `x0` every other vertex is the end of a PC path starting at `x0` with first colour `c`,
then `n + 1 ≤ 2 ^ rho σ`.

Counting device (same count as REACH §4.1, organised by ends instead of paths): `E σ c x k` is the set
of ends of alternating walks with `k` steps from `x`, first colour `c`; it has at most `2^k` elements
because every vertex has at most two neighbours of each colour (`card_nbrs`).
-/
import RhoMinLean.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace RhoMin

variable {n : ℕ}

/-- The neighbours of `x` in colour `c`. -/
def nbrs (σ : Equiv.Perm (Fin n)) (c : Bool) (x : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun y => Adj σ c x y)

theorem card_nbrs (σ : Equiv.Perm (Fin n)) (c : Bool) (x : Fin n) : (nbrs σ c x).card ≤ 2 := by
  let f : Fin n → ℕ := fun y => if c then (σ y).val else y.val
  have hf : Set.MapsTo f (nbrs σ c x : Set (Fin n)) ({f x + 1, f x - 1} : Finset ℕ) := by
    intro y hy
    simp only [nbrs, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff, f]
    cases c <;> simp only [Adj, PAdj, VAdj] at hy <;> simp <;> omega
  have hinj : Set.InjOn f (nbrs σ c x : Set (Fin n)) := by
    intro y _ z _ h
    cases c
    · exact Fin.ext (by simpa [f] using h)
    · exact σ.injective (Fin.ext (by simpa [f] using h))
  exact (Finset.card_le_card_of_injOn f hf hinj).trans (Finset.card_le_two)

/-- Ends of alternating walks with `k` steps from `x`, first colour `c`. -/
def E (σ : Equiv.Perm (Fin n)) : Bool → Fin n → ℕ → Finset (Fin n)
  | _, x, 0 => {x}
  | c, x, k + 1 => (nbrs σ c x).biUnion (fun y => E σ (!c) y k)

theorem card_E (σ : Equiv.Perm (Fin n)) : ∀ k c x, (E σ c x k).card ≤ 2 ^ k
  | 0, c, x => by simp [E]
  | k + 1, c, x => by
    simp only [E]
    calc _ ≤ (nbrs σ c x).card * 2 ^ k :=
          Finset.card_biUnion_le_card_mul _ _ _ (fun y _ => card_E σ k (!c) y)
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_right _ (card_nbrs σ c x)
      _ = 2 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

theorem last_mem_E (σ : Equiv.Perm (Fin n)) :
    ∀ (l : List (Fin n)) (x : Fin n) (c : Bool), Alt σ c (x :: l) →
      (x :: l).getLast (List.cons_ne_nil _ _) ∈ E σ c x l.length
  | [], x, c, _ => by simp [E]
  | y :: l, x, c, h => by
    simp only [Alt] at h
    rw [List.getLast_cons (List.cons_ne_nil _ _)]
    simp only [List.length_cons, E, Finset.mem_biUnion]
    exact ⟨y, by simpa [nbrs] using h.1, last_mem_E σ l y (!c) h.2⟩

theorem sum_pow_two (r : ℕ) : ∑ k ∈ Finset.range r, 2 ^ k + 1 = 2 ^ r := by
  induction r with
  | zero => simp
  | succ r ih => rw [Finset.sum_range_succ, pow_succ]; omega

/-- Theorem LOG from reach. -/
theorem log_of_reach (σ : Equiv.Perm (Fin n)) (x0 : Fin n) (c : Bool)
    (h : ∀ t, t ≠ x0 → ∃ l : List (Fin n), (x0 :: l).Nodup ∧ Alt σ c (x0 :: l) ∧
      (x0 :: l).getLast (List.cons_ne_nil _ _) = t) :
    n + 1 ≤ 2 ^ rho σ := by
  classical
  have h1 : 1 ≤ rho σ := le_rho (l := [x0]) ⟨List.nodup_singleton _, c, trivial⟩
  have hsub : (Finset.univ : Finset (Fin n)) ⊆ (Finset.range (rho σ)).biUnion (E σ c x0) := by
    intro t _
    simp only [Finset.mem_biUnion, Finset.mem_range]
    by_cases ht : t = x0
    · exact ⟨0, h1, by simp [E, ht]⟩
    · obtain ⟨l, hnd, ha, hl⟩ := h t ht
      have := le_rho (σ := σ) ⟨hnd, c, ha⟩
      refine ⟨l.length, by simp at this; omega, ?_⟩
      rw [← hl]; exact last_mem_E σ l x0 c ha
  have := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  simp only [Finset.card_univ, Fintype.card_fin] at this
  have h2 := Finset.sum_le_sum (fun k (_ : k ∈ Finset.range (rho σ)) => card_E σ k c x0)
  have h3 := sum_pow_two (rho σ)
  omega

end RhoMin
