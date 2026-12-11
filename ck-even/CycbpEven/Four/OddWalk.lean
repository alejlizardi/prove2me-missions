/-
# `k = 4`: shortest odd walks and the round in which an odd pair is joined

Source: CT-EVEN, `FINDINGS.md`, R1.12 Addendum (k = 4): "By Part I Claim 6.8 a shortest odd walk
between two vertices of a graph on m vertices is the walk of such a structure, with L ≤ 2m - 5",
and Theorem K4.2(b).

* `exists_foldWalk_of_odd_walk`: two distinct vertices joined by an odd walk are the ends of a
  fold walk (two-path structure) of odd length `L` with `L = 1` or `L + 5 ≤ 2m`, `m = |V|`.
  The fold shape is FMS I Claim 6.7 (`MinOddWalk.rep_odd`, `MinOddWalk.rep_sum`, as in
  `exists_foldWalk`, which assumes a connected non-bipartite graph; only an odd walk between the
  two vertices is needed). The length bound is `FoldWalk.card_arms` plus parity.
* `adj_of_oddWalk_four`: if `x ≠ y` are joined by an odd walk and `2m - 4 ≤ 3^i`, then `xy` is an
  edge of `G_i` (S(i) of Theorem K4.1).

Status: 0 `sorry`, 0 `axiom`.
-/
import CycbpEven.Four.K41
import FMS1.Support.Even.Upper.NonBip.RepSum
import FMS1.Support.Even.Upper.NonBip.FoldCard

namespace Cycbp

open SimpleGraph

universe u

/-- A shortest odd walk from `x` to `y` exists as soon as some odd walk does. -/
theorem exists_minOddWalk_of_walk {V : Type u} {G : SimpleGraph V} {x y : V} (w : G.Walk x y)
    (hw : Odd w.length) : ∃ (L : ℕ) (u : ℕ → V), MinOddWalk G x y L u := by
  classical
  have hex : ∃ n, ∃ u : ℕ → V, Odd n ∧ WalkFn G n u ∧ u 0 = x ∧ u n = y :=
    ⟨w.length, fun p => w.getVert p, hw, fun _ hp => w.adj_getVert_succ hp, w.getVert_zero,
      w.getVert_length⟩
  obtain ⟨u, h1, h2, h3, h4⟩ := Nat.find_spec hex
  exact ⟨Nat.find hex, u, ⟨h1, h2, h3, h4, fun L' u' o w s t => Nat.find_min' hex ⟨u', o, w, s, t⟩⟩⟩

/-- **Claim 6.7/6.8 with the length bound.** Two distinct vertices `x, y` of a finite graph that
are joined by a walk with an odd number of edges are the ends `u 0 = x`, `u L = y` of a fold walk
(two-path structure) `FoldWalk G u L c` with `c < L`, `L` odd, and `L = 1` or `L + 5 ≤ 2|V|`. -/
theorem exists_foldWalk_of_odd_walk {V : Type u} [Fintype V] (G : SimpleGraph V) (x y : V)
    (hxy : x ≠ y) (w : G.Walk x y) (hw : Odd w.length) :
    ∃ (u : ℕ → V) (L c : ℕ), FoldWalk G u L c ∧ c < L ∧ Odd L ∧
      (L = 1 ∨ L + 5 ≤ 2 * Fintype.card V) ∧ u 0 = x ∧ u L = y := by
  obtain ⟨L, u, h⟩ := exists_minOddWalk_of_walk w hw
  have hL : L % 2 = 1 := Nat.odd_iff.mp h.odd
  -- the fold shape, in one of the two directions
  obtain ⟨u', c, hf, hcL, hlc, hends⟩ : ∃ (u' : ℕ → V) (c : ℕ), FoldWalk G u' L c ∧ c < L ∧
      L ≤ 2 * c + 1 ∧ ((u' 0 = x ∧ u' L = y) ∨ (u' 0 = y ∧ u' L = x)) := by
    by_cases hr : ∃ p q, p < q ∧ q ≤ L ∧ u p = u q
    · obtain ⟨p0, q0, h0, hq0, he0⟩ := hr
      have hs : (q0 - p0) % 2 = 1 := Nat.odd_iff.mp (h.rep_odd h0 hq0 he0)
      rcases le_or_gt L (p0 + q0) with hsL | hsL
      · refine ⟨u, (p0 + q0 - 1) / 2, ⟨h.walk, fun p q hpq hq he => ?_⟩, by omega, by omega,
          Or.inl ⟨h.start, h.stop⟩⟩
        have := h.rep_sum hpq hq he h0 hq0 he0
        omega
      · refine ⟨fun t => u (L - t), (2 * L - (p0 + q0) - 1) / 2, ⟨fun t ht => ?_,
          fun p q hpq hq he => ?_⟩, by omega, by omega, Or.inr ⟨?_, ?_⟩⟩
        · have := (h.walk (L - (t + 1)) (by omega)).symm
          rwa [show L - (t + 1) + 1 = L - t by omega] at this
        · have := h.rep_sum (p := L - q) (q := L - p) (by omega) (by omega) he.symm h0 hq0 he0
          omega
        · simpa using h.stop
        · simpa using h.start
    · exact ⟨u, L - 1, ⟨h.walk, fun p q hpq hq he => absurd ⟨p, q, hpq, hq, he⟩ hr⟩, by omega,
        by omega, Or.inl ⟨h.start, h.stop⟩⟩
  -- the length bound
  have hne : u' 0 ≠ u' L := by
    rcases hends with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [h0, h1]; exact hxy
    · rw [h0, h1]; exact hxy.symm
  have hbound : L = 1 ∨ L + 5 ≤ 2 * Fintype.card V := by
    rcases (by omega : L = 1 ∨ 3 ≤ L) with h1 | h3
    · exact Or.inl h1
    · obtain ⟨hc1, hc2⟩ := hf.card_arms hcL hlc h3 hne
      right
      omega
  rcases hends with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact ⟨u', L, c, hf, hcL, h.odd, hbound, h0, h1⟩
  · refine ⟨fun t => u' (L - t), L, L - 1 - c, hf.rev hcL, by omega, h.odd, hbound, ?_, ?_⟩
    · simpa using h1
    · simpa using h0

/-- **Odd pairs are joined by round `⌈log₃(2m - 4)⌉`.** In a graph on `m` vertices, two distinct
vertices joined by a walk with an odd number of edges are adjacent in `G_i` whenever
`2m - 4 ≤ 3^i`. -/
theorem adj_of_oddWalk_four {V : Type u} [Fintype V] (G : SimpleGraph V) (x y : V) (hxy : x ≠ y)
    (w : G.Walk x y) (hw : Odd w.length) (i : ℕ) (hi : 2 * Fintype.card V - 4 ≤ 3 ^ i) :
    (proc 4 G i).Adj x y := by
  obtain ⟨u, L, c, hf, hcL, hodd, hL, rfl, rfl⟩ := exists_foldWalk_of_odd_walk G x y hxy w hw
  rcases hL with rfl | hL
  · exact le_proc 4 G i (hf.walk 0 (by omega))
  · have hp : 3 ^ i % 2 = 1 := by rw [Nat.pow_mod]; norm_num
    obtain ⟨m, hm⟩ := hodd
    exact (k41_four G i).1 u L c hf hcL ⟨m, hm⟩ hxy (by omega)

end Cycbp
