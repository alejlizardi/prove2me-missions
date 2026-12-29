import EveryCaterpillar.Defs.PathBlocks
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Flatten
import Mathlib.Algebra.Order.Group.Nat

/-!
# Lists of vertices: cliques as chains, cutting long chains, picking entries
-/

namespace EveryCaterpillar

/-- A list without repetition whose entries are pairwise adjacent is a chain, in any order. -/
theorem isChain_of_clique {S : Type*} {r : S → S → Prop} {l : List S} (hn : l.Nodup)
    (h : ∀ u ∈ l, ∀ v ∈ l, u ≠ v → r u v) : l.IsChain r := by
  refine List.Pairwise.isChain ?_
  exact hn.imp_of_mem fun {a b} ha hb hab => h a ha b hb hab

/-- An entry of a list can be moved to the front. -/
theorem exists_perm_cons {S : Type*} {x : S} {l : List S} (h : x ∈ l) : ∃ m, l.Perm (x :: m) := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem h
  exact ⟨s ++ t, List.perm_middle⟩

/-- Two different entries of a list can be moved to the front. -/
theorem exists_perm_cons_cons {S : Type*} {x y : S} {l : List S} (hx : x ∈ l) (hy : y ∈ l)
    (h : x ≠ y) : ∃ m, l.Perm (x :: y :: m) := by
  obtain ⟨m, hm⟩ := exists_perm_cons hx
  have hy' : y ∈ m := (List.mem_cons.1 (hm.mem_iff.1 hy)).resolve_left h.symm
  obtain ⟨n, hn⟩ := exists_perm_cons hy'
  exact ⟨n, hm.trans (hn.cons x)⟩

/-- Cutting (L8.1): a chain with `a * m` entries is cut into chains with `a` entries each. -/
theorem exists_cut {S : Type*} {r : S → S → Prop} (a : ℕ) : ∀ (m : ℕ) (l : List S),
    l.length = a * m → l.IsChain r →
      ∃ Q : List (List S), Q.flatten = l ∧ ∀ q ∈ Q, q.length = a ∧ q.IsChain r := by
  intro m
  induction m with
  | zero =>
    intro l hl _
    exact ⟨[], by simpa using (List.length_eq_zero_iff.1 (by simpa using hl)).symm, by simp⟩
  | succ m ih =>
    intro l hl hc
    rw [Nat.mul_succ] at hl
    obtain ⟨Q, h1, h2⟩ := ih (l.drop a) (by rw [List.length_drop]; omega)
      (hc.infix (List.drop_suffix a l).isInfix)
    refine ⟨l.take a :: Q, by rw [List.flatten_cons, h1, List.take_append_drop], ?_⟩
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact ⟨by rw [List.length_take]; omega, hc.infix (List.take_prefix a l).isInfix⟩
    · exact h2 q hq

/-- Cutting several chains at once: if all lengths are multiples of `a`, the chains are cut into
chains with `a` entries each. -/
theorem exists_cut_all {S : Type*} {r : S → S → Prop} (a : ℕ) : ∀ (L : List (List S)),
    (∀ l ∈ L, a ∣ l.length ∧ l.IsChain r) →
      ∃ Q : List (List S), Q.flatten = L.flatten ∧ ∀ q ∈ Q, q.length = a ∧ q.IsChain r := by
  intro L
  induction L with
  | nil => exact fun _ => ⟨[], rfl, by simp⟩
  | cons l L ih =>
    intro h
    obtain ⟨⟨m, hm⟩, hc⟩ := h l (by simp)
    obtain ⟨Q1, h1, h2⟩ := exists_cut a m l hm hc
    obtain ⟨Q2, h3, h4⟩ := ih fun k hk => h k (by simp [hk])
    refine ⟨Q1 ++ Q2, by simp [h1, h3], fun q hq => ?_⟩
    rcases List.mem_append.1 hq with hq | hq
    · exact h2 q hq
    · exact h4 q hq

/-- Two chains are joined at an edge. -/
theorem isChain_join {S : Type*} {r : S → S → Prop} {l l' : List S} {x y : S}
    (h1 : (l ++ [x]).IsChain r) (h2 : r x y) (h3 : (y :: l').IsChain r) :
    (l ++ x :: y :: l').IsChain r :=
  List.isChain_append_cons_cons.2 ⟨h1, h2, h3⟩

/-- In a linear forest that is a subgraph of `H`, the listed paths are chains in `H`. -/
theorem IsPathBlocks.isChain {S : Type*} {F H : SimpleGraph S} {P : List (List S)}
    (hP : IsPathBlocks F P) (hH : F ≤ H) : ∀ l ∈ P, l.IsChain H.Adj := by
  intro l hl
  rw [List.isChain_iff_forall_rel_of_append_cons_cons]
  rintro u v l1 l2 rfl
  exact hH ((hP.adj_iff u v).2 ⟨_, hl, Or.inl ⟨l1, l2, by simp⟩⟩)

end EveryCaterpillar
