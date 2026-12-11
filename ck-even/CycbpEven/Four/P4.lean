/-
# `k = 4`: Lemma P4 and the odd-walk invariant

Source: CT-EVEN, `FINDINGS.md`, R1.12 Addendum (k = 4), Lemma P4.

* `adj_of_odd_path_four` (Lemma P4): the ends of a path with `d` edges, `d` odd, `d ≤ 3^i`, are
  adjacent in `G_i`. For `i ≥ 2` and `d ≥ 3` this is Lemma H (`adj_of_odd_path`) at `k = 4`.
* `exists_odd_walk_of_proc_adj`: for even `k`, the process only joins pairs that are joined in `G`
  by a walk with an odd number of edges.

Status: 0 `sorry`, 0 `axiom`.
-/
import CycbpEven.Hops

namespace Cycbp

open SimpleGraph

universe u

/-- **Lemma P4.** In any graph, the ends of a path with `d` edges, `d` odd, `d ≤ 3^i`, are adjacent
after `i` rounds of the `C_4`-process. -/
theorem adj_of_odd_path_four {V : Type u} {G : SimpleGraph V} {u : ℕ → V} {x y : V} {d i : ℕ}
    (hu : IsPathFn G (d + 1) u x y) (hodd : d % 2 = 1) (hd : d ≤ 3 ^ i) :
    (proc 4 G i).Adj x y := by
  rcases (by omega : d = 1 ∨ 3 ≤ d) with rfl | h3
  · have h := hu.adj 0 (by omega)
    have hs := hu.stop
    rw [hu.start] at h
    simp only [Nat.add_sub_cancel] at hs
    rw [hs] at h
    exact le_proc 4 G i h
  · have hxy : x ≠ y := by
      intro e
      have hs := hu.stop
      simp only [Nat.add_sub_cancel] at hs
      have := hu.inj 0 d (by omega) (by omega) (by rw [hu.start, hs]; exact e)
      omega
    have hi1 : 1 ≤ i := by
      rcases Nat.eq_zero_or_pos i with rfl | h
      · simp at hd; omega
      · exact h
    rcases (by omega : i = 1 ∨ 2 ≤ i) with rfl | hi2
    · have hd3 : d = 3 := by simp at hd; omega
      subst hd3
      exact adj_succ_of_hasKPath (r := 0) (by rw [proc_zero]; exact hu.hasKPath) hxy
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
      refine adj_of_odd_path (k := 4) (by norm_num) ⟨2, rfl⟩ hu hodd (by omega) (by omega) ?_
      have : (3 : ℕ) ^ (j + 2) = 3 ^ j * 9 := by rw [pow_add]; norm_num
      norm_num
      omega

/-- Walks of `G_i` have, up to parity, the same lengths as walks of `G`. -/
theorem walk_parity_of_adj {V : Type u} {G H : SimpleGraph V}
    (hH : ∀ a b, H.Adj a b → ∃ w : G.Walk a b, Odd w.length) :
    ∀ {a b : V} (p : H.Walk a b), ∃ w : G.Walk a b, w.length % 2 = p.length % 2 := by
  intro a b p
  induction p with
  | nil => exact ⟨Walk.nil, rfl⟩
  | cons h p ih =>
    obtain ⟨w1, hw1⟩ := hH _ _ h
    obtain ⟨w2, hw2⟩ := ih
    refine ⟨w1.append w2, ?_⟩
    rw [Walk.length_append, Walk.length_cons]
    obtain ⟨m, hm⟩ := hw1
    omega

/-- For even `k`, two vertices adjacent after `i` rounds of the `C_k`-process are joined in `G` by
a walk with an odd number of edges. -/
theorem exists_odd_walk_of_proc_adj {V : Type u} {k : ℕ} (heven : Even k) (G : SimpleGraph V)
    (i : ℕ) (x y : V) (h : (proc k G i).Adj x y) : ∃ w : G.Walk x y, Odd w.length := by
  induction i generalizing x y with
  | zero => exact ⟨Walk.cons (show G.Adj x y from h) Walk.nil, by simp⟩
  | succ i ih =>
    rw [proc_succ] at h
    rcases h with h | ⟨-, p, -, hl⟩
    · exact ih x y h
    · obtain ⟨w, hw⟩ := walk_parity_of_adj ih p
      refine ⟨w, ?_⟩
      rw [Nat.odd_iff, hw]
      obtain ⟨m, hm⟩ := heven
      omega

end Cycbp
