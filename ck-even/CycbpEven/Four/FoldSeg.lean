/-
# `k = 4`: segments of a two-path structure

Source: CT-EVEN, `FINDINGS.md`, R1.12 Addendum (k = 4), "Two-path structure".

The source's two-path structure (paths `v_0 … v_l`, `w_0 … w_{l'}`, `v_0 w_0` an edge, `v_j ≠ w_{j'}`
for `j ≠ j'`) is exactly a fold walk `FoldWalk G u L c` (published definition, FMS I Claim 6.7) with
`c = l`, `L = l + l' + 1`, `v_j = u (c - j)`, `w_j = u (c + 1 + j)`. Positions `p < q` carry the same
vertex only if `p + q = 2c + 1`.

* `FoldWalk.sub`: a sub-structure (positions `s … e`, `s ≤ c`) is again a fold walk;
* `FoldWalk.rev`: reversal (`l ↔ l'`);
* `FoldWalk.pathFn`: a segment `s … e` with `c ≤ s` or `e ≤ c + 1` is a path;
* `fold_witness`: the witness `x, p, q, y` of one round, with distinctness from positions.

Status: 0 `sorry`, 0 `axiom`.
-/
import CycbpEven.Four.P4
import FMS1.Support.Even.Upper.NonBip.Fold
import Mathlib.Tactic.IntervalCases

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u} {G : SimpleGraph V}

theorem FoldWalk.sub {u : ℕ → V} {L c : ℕ} (h : FoldWalk G u L c) {s e : ℕ} (hs : s ≤ c)
    (he : e ≤ L) : FoldWalk G (fun t => u (s + t)) (e - s) (c - s) := by
  refine ⟨fun t ht => ?_, fun p q hpq hq heq => ?_⟩
  · have := h.walk (s + t) (by omega)
    rwa [show s + t + 1 = s + (t + 1) by omega] at this
  · have := h.sym (s + p) (s + q) (by omega) (by omega) heq
    omega

theorem FoldWalk.rev {u : ℕ → V} {L c : ℕ} (h : FoldWalk G u L c) (hcL : c < L) :
    FoldWalk G (fun t => u (L - t)) L (L - 1 - c) := by
  refine ⟨fun t ht => ?_, fun p q hpq hq heq => ?_⟩
  · have := (h.walk (L - (t + 1)) (by omega)).symm
    rwa [show L - (t + 1) + 1 = L - t by omega] at this
  · have := h.sym (L - q) (L - p) (by omega) (by omega) heq.symm
    omega

theorem FoldWalk.pathFn {u : ℕ → V} {L c : ℕ} (h : FoldWalk G u L c) (hcL : c < L) {s e : ℕ}
    (hse : s ≤ e) (he : e ≤ L) (hsc : c ≤ s ∨ e ≤ c + 1) :
    IsPathFn G (e - s + 1) (fun t => u (s + t)) (u s) (u e) := by
  have hc : u c ≠ u (c + 1) := G.ne_of_adj (h.walk c hcL)
  refine ⟨by omega, by simp, show u (s + (e - s + 1 - 1)) = u e by congr 1; omega, fun t ht => ?_, fun p q hp hq heq => ?_⟩
  · have := h.walk (s + t) (by omega)
    rwa [show s + t + 1 = s + (t + 1) by omega] at this
  · have heq' : u (s + p) = u (s + q) := heq
    by_contra hpq
    rcases Nat.lt_or_gt_of_ne hpq with hlt | hlt
    · have := h.sym (s + p) (s + q) (by omega) (by omega) heq
      have e1 : s + p = c := by omega
      have e2 : s + q = c + 1 := by omega
      rw [e1, e2] at heq'
      exact hc heq'
    · have := h.sym (s + q) (s + p) (by omega) (by omega) heq.symm
      have e1 : s + q = c := by omega
      have e2 : s + p = c + 1 := by omega
      rw [e1, e2] at heq'
      exact hc heq'.symm

/-- A path segment of a fold walk with an odd number `≤ 3^i` of edges: its ends are adjacent in
`G_i` (Lemma P4). -/
theorem FoldWalk.segP {u : ℕ → V} {L c : ℕ} (h : FoldWalk G u L c) (hcL : c < L) {s e i : ℕ}
    (hse : s ≤ e) (he : e ≤ L) (hsc : c ≤ s ∨ e ≤ c + 1) (hodd : (e - s) % 2 = 1)
    (hd : e - s ≤ 3 ^ i) : (proc 4 G i).Adj (u s) (u e) :=
  adj_of_odd_path_four (h.pathFn hcL hse he hsc) hodd hd

/-- The witness of one round: four vertices `x, p, q, y`, consecutive ones adjacent in `G_i`. -/
theorem adj_succ_of_four {i : ℕ} {x p q y : V} (h1 : (proc 4 G i).Adj x p)
    (h2 : (proc 4 G i).Adj p q) (h3 : (proc 4 G i).Adj q y) (hxq : x ≠ q) (hpy : p ≠ y)
    (hxy : x ≠ y) : (proc 4 G (i + 1)).Adj x y := by
  have hxp := (proc 4 G i).ne_of_adj h1
  have hpq := (proc 4 G i).ne_of_adj h2
  have hqy := (proc 4 G i).ne_of_adj h3
  let f : ℕ → V := fun t => if t = 0 then x else if t = 1 then p else if t = 2 then q else y
  have hf : IsPathFn (proc 4 G i) 4 f x y := by
    refine ⟨by norm_num, by simp [f], by simp [f], fun t ht => ?_, fun a b ha hb heq => ?_⟩
    · have ht3 : t < 3 := by omega
      interval_cases t <;> simpa [f]
    · interval_cases a <;> interval_cases b <;> simp_all [f, eq_comm]
  exact adj_succ_of_hasKPath hf.hasKPath hxy

/-- The witness `u 0, u p, u q, u L` on a fold walk; distinctness from the positions. -/
theorem FoldWalk.witness {u : ℕ → V} {L c : ℕ} (hf : FoldWalk G u L c) {i p q : ℕ} (hpq : p < q)
    (hqL : q < L) (h1 : (proc 4 G i).Adj (u 0) (u p)) (h2 : (proc 4 G i).Adj (u p) (u q))
    (h3 : (proc 4 G i).Adj (u q) (u L)) (hq : q ≠ 2 * c + 1) (hp : p + L ≠ 2 * c + 1)
    (hne : u 0 ≠ u L) : (proc 4 G (i + 1)).Adj (u 0) (u L) := by
  refine adj_succ_of_four h1 h2 h3 (fun e => ?_) (fun e => ?_) hne
  · have := hf.sym 0 q (by omega) (by omega) e
    omega
  · have := hf.sym p L (by omega) le_rfl e
    omega

end Cycbp
