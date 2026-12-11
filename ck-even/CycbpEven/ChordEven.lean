/-
# The chord theorem for even `k` (CT-EVEN, FINDINGS R1.4, Theorem E3(a))

`J(k,j)` is the cycle `c_0 ⋯ c_{k-1}` with the chord `c_0 c_j`, `k ≥ 6` even, `2 ≤ j ≤ k/2`, and
`T = ⌊(k-j)/2⌋ + 1`.

* `chord_theorem_even`: for even `j`, the graph after `T` rounds is complete.
* `chord_bip`: for odd `j`, after `T` rounds every pair `c_x c_y` with `x + y` odd is an edge.

The invariants `Bip`, `Arc`, `Hub`, `Cl` and the steps P, A, K, E are those of the published odd
proof (`FMS1/Cycbp/Chord*.lean`, and `CycbpEven/ChordWk.lean` for three boundary situations). New
here are the schedule for even `k` and the terminal steps:

* `stepB`  (TB):  from `Arc(i)` with the arc equal to the whole cycle, all pairs of odd index sum;
* `stepE_last` (TE1): from `Cl(i)` with one vertex `u` outside the arc, every pair but one (`KE`);
* `stepK_last`: the same from `Hub` when `k = 2j + 2`;
* `stepKE` (TE2): from `KE`, the complete graph;
* `stepP_dh`, `stepD` (TD): for `j = k/2`, the set `DH` and from it the complete graph.

Status: 0 `sorry`, 0 `axiom`.
-/
import CycbpEven.ChordWk

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {k : ℕ}

/-! ## KE and the terminal steps TE1, TE2 -/

/-- `KE`: every pair of the window `[-i, j+i+1]` except `c_{-i} c_{j+i}`. -/
def KEP (j i : ℕ) (x y : ℤ) : Prop :=
  -(i : ℤ) ≤ x ∧ x ≤ j + i + 1 ∧ -(i : ℤ) ≤ y ∧ y ≤ j + i + 1 ∧ x ≠ y ∧
  ¬ (x = -i ∧ y = j + i) ∧ ¬ (y = -i ∧ x = j + i)

def HoldsKE (k j i r : ℕ) (hk : 0 < k) : Prop :=
  ∀ x y, KEP j i x y → (JJ k j r).Adj (cv hk x) (cv hk y)

/-- **Terminal step TE1.** `Cl(i)` with `|Y_i| = 1` gives `KE` after round `i + 1`. -/
theorem stepE_last (hk5 : 5 ≤ k) {j i : ℕ} (hj2 : 2 ≤ j) (hje : j % 2 = 0) (hi : 1 ≤ i)
    (hY : j + 2 * i + 2 = k) (H : HoldsCl k j i (by omega)) :
    HoldsKE k j i (i + 1) (by omega) := by
  have hk2 : 2 ≤ k := by omega
  have hk : 0 < k := by omega
  have hjk : j < k := by omega
  have hu : cv hk ((j : ℤ) + i + 1) = cv hk (-(i : ℤ) - 1) := cv_congr hk (by omega)
  have hL : ∀ y : ℤ, -(i : ℤ) ≤ y → y ≤ (j : ℤ) + i →
      (JJ k j (i + 1)).Adj (cv hk (-(i : ℤ) - 1)) (cv hk y) := by
    intro y h0 h1
    rcases (by omega : y = -(i : ℤ) ∨ y = (j : ℤ) + i ∨
        (1 - (i : ℤ) ≤ y ∧ y ≤ (j : ℤ) + i - 1)) with h | h | h
    · exact JJ_cyc' hk2 j (i + 1) (Or.inl (by omega))
    · exact JJ_cyc' hk2 j (i + 1) (Or.inr (Or.inr (Or.inr (by omega))))
    · have := Wk.E1 hk5 hj2 hje hi hY.le H (q := (y + i).toNat) (by omega) (by omega)
      rwa [show ((y + i).toNat : ℤ) - i = y by omega] at this
  have hIn : ∀ x y : ℤ, -(i : ℤ) ≤ x → x ≤ (j : ℤ) + i → -(i : ℤ) ≤ y → y ≤ (j : ℤ) + i → x ≠ y →
      ¬ (x = -(i : ℤ) ∧ y = (j : ℤ) + i) → ¬ (y = -(i : ℤ) ∧ x = (j : ℤ) + i) →
      (JJ k j (i + 1)).Adj (cv hk x) (cv hk y) := by
    intro x y hx0 hx1 hy0 hy1 hxy n1 n2
    by_cases hc : Cl j i x y
    · exact JJ_mono (H x y hc)
    unfold Cl at hc
    rcases (by omega : (x = -(i : ℤ) ∧ y = (j : ℤ) + i - 1) ∨ (y = -(i : ℤ) ∧ x = (j : ℤ) + i - 1) ∨
        (x = 1 - (i : ℤ) ∧ y = (j : ℤ) + i) ∨ (y = 1 - (i : ℤ) ∧ x = (j : ℤ) + i) ∨
        (x = 1 - (i : ℤ) ∧ y = (j : ℤ) + i - 1) ∨ (y = 1 - (i : ℤ) ∧ x = (j : ℤ) + i - 1)) with
      h | h | h | h | h | h
    · rw [h.1, h.2]
      exact (JJ_sig' hk2 hjk (i + 1) (Wk.E2 hk5 hj2 hje hi hY.le H) (by ring) (by ring)).symm
    · rw [h.1, h.2]
      exact JJ_sig' hk2 hjk (i + 1) (Wk.E2 hk5 hj2 hje hi hY.le H) (by ring) (by ring)
    · rw [h.1, h.2]; exact Wk.E2 hk5 hj2 hje hi hY.le H
    · rw [h.1, h.2]; exact (Wk.E2 hk5 hj2 hje hi hY.le H).symm
    · rw [h.1, h.2]; exact Wk.E3 hk5 hj2 hje hi hY.le H
    · rw [h.1, h.2]; exact (Wk.E3 hk5 hj2 hje hi hY.le H).symm
  intro x y hC
  unfold KEP at hC
  rcases (by omega : x = (j : ℤ) + i + 1 ∨ (-(i : ℤ) ≤ x ∧ x ≤ (j : ℤ) + i)) with hx | hx <;>
  rcases (by omega : y = (j : ℤ) + i + 1 ∨ (-(i : ℤ) ≤ y ∧ y ≤ (j : ℤ) + i)) with hy | hy
  · omega
  · rw [hx, hu]; exact hL y hy.1 hy.2
  · rw [hy, hu]; exact (hL x hx.1 hx.2).symm
  · exact hIn x y hx.1 hx.2 hy.1 hy.2 (by omega) (by omega) (by omega)

/-- **Terminal step TE2.** From `KE` in `J_r` (`j + 2i + 2 = k`), `J_{r+1}` is complete: the path
`c_{-i}, …, c_{j+i-1}, u, c_{j+i}` certifies the missing pair. -/
theorem stepKE (hk5 : 5 ≤ k) {j i r : ℕ} (hY : j + 2 * i + 2 = k)
    (H : HoldsKE k j i r (by omega)) : JJ k j (r + 1) = ⊤ := by
  have hk2 : 2 ≤ k := by omega
  have hk : 0 < k := by omega
  have L0 : (JJ k j (r + 1)).Adj (cv hk (-(i : ℤ))) (cv hk ((j : ℤ) + i)) := by
    refine JJ_blocks hk2 (i := r) ⟨-(i : ℤ), true, j + 2 * i⟩
      [⟨(j : ℤ) + i + 1, true, 1⟩, ⟨(j : ℤ) + i, true, 1⟩]
      (-(i : ℤ)) (-(i : ℤ)) ((j : ℤ) + i) (by blk_tac) (by blk_tac) (by blk_tac) (by blk_tac) ?_
      (by blk_tac) (by blk_tac)
    jumps
    · exact H _ _ (by unfold KEP; omega)
    · exact JJ_cyc' hk2 j r (Or.inr (Or.inl (by omega)))
  ext u v
  simp only [top_adj]
  refine ⟨fun h => (JJ k j (r + 1)).ne_of_adj h, fun huv => ?_⟩
  obtain ⟨x, hx0, hx1, rfl⟩ := exists_cv hk u (-(i : ℤ))
  obtain ⟨y, hy0, hy1, rfl⟩ := exists_cv hk v (-(i : ℤ))
  have hxy : x ≠ y := fun e => huv (by rw [e])
  by_cases hl : KEP j i x y
  · exact JJ_mono (H x y hl)
  unfold KEP at hl
  rcases (by omega : (x = -(i : ℤ) ∧ y = (j : ℤ) + i) ∨ (y = -(i : ℤ) ∧ x = (j : ℤ) + i)) with h | h
  · rw [h.1, h.2]; exact L0
  · rw [h.1, h.2]; exact L0.symm

/-- **Step K with `|Y_g| = 1`** (`k = 2j + 2`): `KE` after round `g + 1`. -/
theorem stepK_last (hk5 : 5 ≤ k) {j g : ℕ} (hg2 : 2 ≤ g) (hj : j = 2 * g) (hk : k = 2 * j + 2)
    (H : HoldsHub k j g (by omega)) : HoldsKE k j g (g + 1) (by omega) := by
  have hk2 : 2 ≤ k := by omega
  have hk0 : 0 < k := by omega
  have hjh : 2 * j + 1 ≤ k := by omega
  have hu : cv hk0 ((j : ℤ) + g + 1) = cv hk0 (-(g : ℤ) - 1) := cv_congr hk0 (by omega)
  have hL : ∀ y : ℤ, -(g : ℤ) ≤ y → y ≤ (j : ℤ) + g →
      (JJ k j (g + 1)).Adj (cv hk0 (-(g : ℤ) - 1)) (cv hk0 y) := by
    intro y h0 h1
    rcases (by omega : y = (j : ℤ) + g ∨ y ≤ (j : ℤ) + g - 1) with h | h
    · exact JJ_cyc' hk2 j (g + 1) (Or.inr (Or.inr (Or.inr (by omega))))
    · exact Wk.K3 hk5 hg2 hj hjh H (by omega) h0 h
  intro x y hC
  unfold KEP at hC
  rcases (by omega : x = (j : ℤ) + g + 1 ∨ (-(g : ℤ) ≤ x ∧ x ≤ (j : ℤ) + g)) with hx | hx <;>
  rcases (by omega : y = (j : ℤ) + g + 1 ∨ (-(g : ℤ) ≤ y ∧ y ≤ (j : ℤ) + g)) with hy | hy
  · omega
  · rw [hx, hu]; exact hL y hy.1 hy.2
  · rw [hy, hu]; exact (hL x hx.1 hx.2).symm
  · exact K_arc hk5 hg2 hj hjh H hx.1 hx.2 hy.1 hy.2 (by omega) (by omega) (by omega)

/-! ## Terminal step TB (`j` odd, the arc is the whole cycle) -/

section StepB

variable (hk5 : 5 ≤ k) {j i : ℕ} (hj3 : 3 ≤ j) (hjo : j % 2 = 1) (hi : j ≤ 2 * i + 1)
  (hN : j + 2 * i + 1 = k) (H : HoldsArc k j i (by omega))

include hk5 hj3 hjo hi hN H

/-- (A2) with `Y` empty, `y_1 y_{2N-2}`: `1, 0, 2N-1, ↑[2, 2N-2]`. -/
theorem B2 :
    (JJ k j (i + 1)).Adj (cv (by omega) (1 - (i : ℤ))) (cv (by omega) ((j : ℤ) + i - 1)) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := i) ⟨1 - (i : ℤ), false, 2⟩
    [⟨(j : ℤ) + i, true, 1⟩, ⟨2 - (i : ℤ), true, j + 2 * i - 2⟩]
    (-(i : ℤ)) (1 - (i : ℤ)) ((j : ℤ) + i - 1) (by blk_tac) (by blk_tac) (by blk_tac) (by blk_tac) ?_
    (by blk_tac) (by blk_tac)
  jumps <;> exact adjArc hk2 (by omega) (by omega) H (by unfold Arc; omega)

/-- (A3) with `Y` empty, `y_{N-2} y_{N+1}`: `↓[N-2, 0], ↓[2N-1, N+2], N-1, N, N+1`. -/
theorem B3 (hi0 : 2 * i + 1 = j) (hj5 : 5 ≤ j) :
    (JJ k j (i + 1)).Adj (cv (by omega) ((i : ℤ) - 1)) (cv (by omega) ((j : ℤ) - i + 1)) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := i) ⟨(i : ℤ) - 1, false, j - 1⟩
    [⟨(j : ℤ) + i, false, j - 2⟩, ⟨(i : ℤ), true, 3⟩]
    (-(i : ℤ)) ((i : ℤ) - 1) ((j : ℤ) - i + 1) (by blk_tac) (by blk_tac) (by blk_tac) (by blk_tac) ?_
    (by blk_tac) (by blk_tac)
  jumps <;> exact adjArc hk2 (by omega) (by omega) H (by unfold Arc; omega)

/-- The pair `c_{i-1} c_{j-i+1}` when `2i + 1 = j` (for `j = 3` it is the chord). -/
theorem B3' (hi0 : 2 * i + 1 = j) :
    (JJ k j (i + 1)).Adj (cv (by omega) ((i : ℤ) - 1)) (cv (by omega) ((j : ℤ) - i + 1)) := by
  have hk2 : 2 ≤ k := by omega
  rcases (by omega : 5 ≤ j ∨ j = 3) with hj | hj
  · exact B3 hk5 hj3 hjo hi hN H hi0 hj
  · exact JJ_mono (adjArc hk2 (by omega) (by omega) H (by omega))

/-- **Terminal step TB.** From `Arc(i)` with `j + 2i + 1 = k`: every pair of the arc with odd index
sum is an edge of `J_{i+1}`. -/
theorem stepB {x y : ℤ}
    (hx0 : -(i : ℤ) ≤ x) (hx1 : x ≤ (j : ℤ) + i) (hy0 : -(i : ℤ) ≤ y) (hy1 : y ≤ (j : ℤ) + i)
    (hp : (x + y) % 2 = 1) : (JJ k j (i + 1)).Adj (cv (by omega) x) (cv (by omega) y) := by
  have hk2 : 2 ≤ k := by omega
  by_cases n1 : x = -(i : ℤ) ∧ y = (j : ℤ) + i
  · rw [n1.1, n1.2]; exact JJ_cyc' hk2 j (i + 1) (Or.inr (Or.inr (Or.inr (by omega))))
  by_cases n2 : y = -(i : ℤ) ∧ x = (j : ℤ) + i
  · rw [n2.1, n2.2]; exact JJ_cyc' hk2 j (i + 1) (Or.inr (Or.inr (Or.inl (by omega))))
  by_cases hc : Arc j i x y
  · exact JJ_mono (H x y hc)
  unfold Arc at hc
  rcases (by omega : (x = 1 - (i : ℤ) ∧ y = (j : ℤ) + i - 1) ∨ (y = 1 - (i : ℤ) ∧ x = (j : ℤ) + i - 1) ∨
      (2 * i + 1 = j ∧ x = (i : ℤ) - 1 ∧ y = (j : ℤ) - i + 1) ∨
      (2 * i + 1 = j ∧ y = (i : ℤ) - 1 ∧ x = (j : ℤ) - i + 1)) with h | h | h | h
  · rw [h.1, h.2]; exact B2 hk5 hj3 hjo hi hN H
  · rw [h.1, h.2]; exact (B2 hk5 hj3 hjo hi hN H).symm
  · rw [h.2.1, h.2.2]; exact B3' hk5 hj3 hjo hi hN H h.1
  · rw [h.2.1, h.2.2]; exact (B3' hk5 hj3 hjo hi hN H h.1).symm

end StepB

/-- The chain of Arc's while the arc is not yet the whole cycle. -/
theorem Arc_chain (hk5 : 5 ≤ k) {j : ℕ} (hj3 : 3 ≤ j) (hjo : j % 2 = 1) {i₀ : ℕ}
    (hi : j ≤ 2 * i₀ + 1) (H : HoldsArc k j i₀ (by omega)) :
    ∀ t, j + 2 * (i₀ + t) + 1 ≤ k → HoldsArc k j (i₀ + t) (by omega) := by
  intro t
  induction t with
  | zero => intro _; exact H
  | succ t ih =>
    intro ht
    exact stepA hk5 hj3 hjo (i := i₀ + t) (by omega) (by omega) (ih (by omega))

/-- **Even chord theorem, odd `j`.** After `⌊(k-j)/2⌋ + 1` rounds every pair of vertices of
`J(k,j)` with odd index sum is an edge. -/
theorem chord_bip (hk6 : 6 ≤ k) (hke : k % 2 = 0) {j : ℕ} (hj3 : 3 ≤ j) (hjo : j % 2 = 1)
    (hjh : 2 * j ≤ k) (u v : Fin k) (huv : (u.val + v.val) % 2 = 1) :
    (JJ k j ((k - j) / 2 + 1)).Adj u v := by
  have hk5 : 5 ≤ k := by omega
  have hk : 0 < k := by omega
  have hA0 : HoldsArc k j ((j - 1) / 2) hk := by
    rcases (by omega : j = 3 ∨ 5 ≤ j) with h3 | h5
    · subst h3; exact Arc_one_three hk5
    · have hB := Wk.Bip_chain hk5 (j := j) (by omega) hjh ((j - 1) / 2 - 1) (by omega)
      rw [show 1 + ((j - 1) / 2 - 1) = (j - 1) / 2 by omega] at hB
      exact Bip_to_Arc hk5 (by omega) hB
  have hA := Arc_chain hk5 hj3 hjo (i₀ := (j - 1) / 2) (by omega) hA0
    ((k - j) / 2 - (j - 1) / 2) (by omega)
  rw [show (j - 1) / 2 + ((k - j) / 2 - (j - 1) / 2) = (k - j) / 2 by omega] at hA
  obtain ⟨x, hx0, hx1, rfl⟩ := exists_cv hk u (-(((k - j) / 2 : ℕ) : ℤ))
  obtain ⟨y, hy0, hy1, rfl⟩ := exists_cv hk v (-(((k - j) / 2 : ℕ) : ℤ))
  have e1 := cv_val hk x
  have e2 := cv_val hk y
  have d : (2 : ℤ) ∣ (k : ℤ) := Int.dvd_of_emod_eq_zero (by omega)
  have f1 := Int.emod_emod_of_dvd x d
  have f2 := Int.emod_emod_of_dvd y d
  exact stepB hk5 hj3 hjo (by omega) (by omega) hA hx0 (by omega) hy0 (by omega) (by omega)

/-! ## Even `j < k/2` -/

/-- The chain of Cl's while at least three vertices are outside the arc. -/
theorem Cl_chain (hk5 : 5 ≤ k) {j : ℕ} (hj2 : 2 ≤ j) (hje : j % 2 = 0) {i₀ : ℕ} (hi : 1 ≤ i₀)
    (H : HoldsCl k j i₀ (by omega)) :
    ∀ t, j + 2 * (i₀ + t) + 1 ≤ k → HoldsCl k j (i₀ + t) (by omega) := by
  intro t
  induction t with
  | zero => intro _; exact H
  | succ t ih =>
    intro ht
    exact stepE hk5 hj2 hje (i := i₀ + t) (by omega) (by omega) (ih (by omega))

/-- From `Cl(i₀)` (`j`, `k` even, `j + 2 i₀ + 2 ≤ k`), `J(k,j)` is complete after `(k-j)/2 + 1`
rounds. -/
theorem Cl_finish_even (hk5 : 5 ≤ k) (hke : k % 2 = 0) {j : ℕ} (hj2 : 2 ≤ j) (hje : j % 2 = 0)
    {i₀ : ℕ} (hi : 1 ≤ i₀) (hroom : j + 2 * i₀ + 2 ≤ k) (H : HoldsCl k j i₀ (by omega)) :
    JJ k j ((k - j) / 2 + 1) = ⊤ := by
  have h := Cl_chain hk5 hj2 hje hi H ((k - j) / 2 - 1 - i₀) (by omega)
  rw [show i₀ + ((k - j) / 2 - 1 - i₀) = (k - j) / 2 - 1 by omega] at h
  have hKE := stepE_last hk5 hj2 hje (i := (k - j) / 2 - 1) (by omega) (by omega) h
  have := stepKE hk5 (by omega) hKE
  rwa [show (k - j) / 2 - 1 + 1 + 1 = (k - j) / 2 + 1 by omega] at this

/-- **Even chord theorem, `j = 2`.** -/
theorem chord_two_even (hk6 : 6 ≤ k) (hke : k % 2 = 0) : JJ k 2 ((k - 2) / 2 + 1) = ⊤ :=
  Cl_finish_even (by omega) hke (j := 2) le_rfl rfl (i₀ := 1) le_rfl (by omega)
    (Cl_one_two (by omega))

/-- **Even chord theorem, even `j ≥ 4`, `j < k/2`.** -/
theorem chord_mid_even (hk6 : 6 ≤ k) (hke : k % 2 = 0) {j : ℕ} (hj4 : 4 ≤ j) (hje : j % 2 = 0)
    (hjh : 2 * j + 2 ≤ k) : JJ k j ((k - j) / 2 + 1) = ⊤ := by
  have hk5 : 5 ≤ k := by omega
  have hB := Bip_chain hk5 (j := j) hj4 (by omega) (j / 2 - 2) (by omega)
  rw [show 1 + (j / 2 - 2) = j / 2 - 1 by omega] at hB
  have hH := stepP_hub hk5 (i := j / 2 - 1) (by omega) (by omega) (by omega) hB
  rw [show j / 2 - 1 + 1 = j / 2 by omega] at hH
  rcases (by omega : k = 2 * j + 2 ∨ 2 * j + 4 ≤ k) with hk | hk
  · have hKE := stepK_last hk5 (g := j / 2) (by omega) (by omega) hk hH
    have := stepKE hk5 (by omega) hKE
    rwa [show j / 2 + 1 + 1 = (k - j) / 2 + 1 by omega] at this
  · have hC := stepK_cl hk5 (g := j / 2) (by omega) (by omega) (by omega) hH (by omega)
    exact Cl_finish_even hk5 hke (by omega) hje (i₀ := j / 2 + 1) (by omega) (by omega) hC

/-! ## `j = k/2` even: the set DH and the terminal step TD

Here `j = 2i + 2`, `k = 4i + 4`, and the window is `[-i, 3i+3]`: the arc `A = [-i, i]`, the vertex
`x₀ = c_{i+1}`, the arc `B = [i+2, 3i+2]`, the vertex `x₁ = c_{3i+3}`. -/

/-- `DH`: every pair containing `x₀` or `x₁`, and every bichromatic pair of `A ∪ B` except
`c_i c_{i+2}` and `c_{-i} c_{3i+2}`. -/
def DHP (i : ℕ) (x y : ℤ) : Prop :=
  -(i : ℤ) ≤ x ∧ x ≤ 3 * i + 3 ∧ -(i : ℤ) ≤ y ∧ y ≤ 3 * i + 3 ∧ x ≠ y ∧
  (x = i + 1 ∨ x = 3 * i + 3 ∨ y = i + 1 ∨ y = 3 * i + 3 ∨
    (((x ≤ i ∧ y ≤ i) ∨ ((i : ℤ) + 2 ≤ x ∧ (i : ℤ) + 2 ≤ y)) ∧ (x + y) % 2 = 1) ∨
    (((x ≤ i ∧ (i : ℤ) + 2 ≤ y) ∨ ((i : ℤ) + 2 ≤ x ∧ y ≤ i)) ∧ (x + y) % 2 = 0 ∧
      ¬ (x = i ∧ y = (i : ℤ) + 2) ∧ ¬ (y = i ∧ x = (i : ℤ) + 2) ∧
      ¬ (x = -i ∧ y = 3 * (i : ℤ) + 2) ∧ ¬ (y = -i ∧ x = 3 * (i : ℤ) + 2)))

def HoldsDH (k j i r : ℕ) (hk : 0 < k) : Prop :=
  ∀ x y, DHP i x y → (JJ k j r).Adj (cv hk x) (cv hk y)

/-- **Step P with `|X_i| = |Y_i| = 1`** (`j = 2i + 2`, `k = 2j`): `DH` after round `i + 1`. -/
theorem stepP_dh (hk5 : 5 ≤ k) {j i : ℕ} (hi : 1 ≤ i) (hXe : 2 * i + 2 = j) (hjk : 2 * j = k)
    (H : HoldsBip k j i (by omega)) : HoldsDH k j i (i + 1) (by omega) := by
  have hX : 2 * i + 2 ≤ j := hXe.le
  have hjh : 2 * j ≤ k := hjk.le
  have hk2 : 2 ≤ k := by omega
  have hk0 : 0 < k := by omega
  have hu : cv hk0 (3 * (i : ℤ) + 3) = cv hk0 (-(i : ℤ) - 1) := cv_congr hk0 (by omega)
  have hZ : ∀ y : ℤ, Wm j i y → ZE j i y ∨ ZE j i ((j : ℤ) - y) := by
    intro y hy; unfold Wm at hy; unfold ZE; omega
  have hg : ∀ y : ℤ, Wm j i y →
      (JJ k j (i + 1)).Adj (cv hk0 ((i : ℤ) + 1)) (cv hk0 y) := by
    intro y hy
    rcases hZ y hy with hz | hz
    · exact Wk.P1 hk5 hi hX hjh H hz
    · have := Wk.P1' hk5 hi hX hjh H hz
      rwa [show (j : ℤ) - i - 1 = (i : ℤ) + 1 by omega] at this
  have hd : ∀ y : ℤ, Wm j i y →
      (JJ k j (i + 1)).Adj (cv hk0 (3 * (i : ℤ) + 3)) (cv hk0 y) := by
    intro y hy
    rcases hZ y hy with hz | hz
    · rw [hu]; exact Wk.P2 hk5 hi hX hjh H hz
    · have := Wk.P2' hk5 hi hX hjh H hz
      rwa [show (j : ℤ) + i + 1 = 3 * (i : ℤ) + 3 by omega] at this
  have hgd : (JJ k j (i + 1)).Adj (cv hk0 ((i : ℤ) + 1)) (cv hk0 (3 * (i : ℤ) + 3)) := by
    have := Wk.P3 hk5 hi hX hjh H
    rwa [show (j : ℤ) + i + 1 = 3 * (i : ℤ) + 3 by omega] at this
  have hW : ∀ z : ℤ, -(i : ℤ) ≤ z → z ≤ 3 * (i : ℤ) + 3 →
      z = (i : ℤ) + 1 ∨ z = 3 * (i : ℤ) + 3 ∨ Wm j i z := by
    intro z h0 h1; unfold Wm; omega
  intro x y hD
  unfold DHP at hD
  obtain ⟨hx0, hx1, hy0, hy1, hxy, hD⟩ := hD
  rcases hW x hx0 hx1 with hx | hx | hx <;> rcases hW y hy0 hy1 with hy | hy | hy
  · omega
  · rw [hx, hy]; exact hgd
  · rw [hx]; exact hg y hy
  · rw [hx, hy]; exact hgd.symm
  · omega
  · rw [hx]; exact hd y hy
  · rw [hy]; exact (hg x hx).symm
  · rw [hy]; exact (hd x hx).symm
  · have hx' := hx
    have hy' := hy
    unfold Wm at hx' hy'
    exact Wk.P_inner hk5 hi hX hjh H hx hy (by unfold BicP; omega) (by unfold Gap; omega)

theorem adjDH (hk2 : 2 ≤ k) {j i r : ℕ} (H : HoldsDH k j i r (by omega))
    {x y : ℤ} (h : DHP i x y ∨ y = x + 1 ∨ x = y + 1 ∨ y = x + 1 - k ∨ x = y + 1 - k) :
    (JJ k j r).Adj (cv (by omega) x) (cv (by omega) y) := by
  rcases h with h | h | h | h | h
  · exact H x y h
  · exact JJ_cyc' hk2 j r (Or.inl h)
  · exact JJ_cyc' hk2 j r (Or.inr (Or.inl h))
  · exact JJ_cyc' hk2 j r (Or.inr (Or.inr (Or.inl h)))
  · exact JJ_cyc' hk2 j r (Or.inr (Or.inr (Or.inr h)))

section StepD

variable (hk5 : 5 ≤ k) {j i r : ℕ} (hi : 1 ≤ i) (hj : j = 2 * i + 2) (hjk : k = 4 * i + 4)
  (H : HoldsDH k j i r (by omega))

include hk5 hi hj hjk H

/-- (TD), `z_{N-1} z_N`: `↓[N-1, 0], x₁, ↓[2N-1, N+1], x₀, N`. -/
theorem D1 : (JJ k j (r + 1)).Adj (cv (by omega) (i : ℤ)) (cv (by omega) ((i : ℤ) + 2)) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := r) ⟨(i : ℤ), false, 2 * i + 1⟩
    [⟨3 * (i : ℤ) + 3, false, 2 * i + 1⟩, ⟨(i : ℤ) + 1, true, 2⟩]
    (-(i : ℤ)) (i : ℤ) ((i : ℤ) + 2) (by blk_tac) (by blk_tac) (by blk_tac) (by blk_tac) ?_
    (by blk_tac) (by blk_tac)
  jumps <;> exact adjDH hk2 H (by unfold DHP; omega)

/-- (TD), `z_{2N-1} z_0`: `↓[2N-1, N], x₀, ↓[N-1, 1], x₁, 0`. -/
theorem D2 :
    (JJ k j (r + 1)).Adj (cv (by omega) (3 * (i : ℤ) + 2)) (cv (by omega) (-(i : ℤ))) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := r) ⟨3 * (i : ℤ) + 2, false, 4 * i + 2⟩
    [⟨3 * (i : ℤ) + 3, true, 1⟩, ⟨-(i : ℤ), true, 1⟩]
    (-(i : ℤ)) (3 * (i : ℤ) + 2) (-(i : ℤ)) (by blk_tac) (by blk_tac) (by blk_tac) (by blk_tac) ?_
    (by blk_tac) (by blk_tac)
  jumps <;> exact adjDH hk2 H (by unfold DHP; omega)

/-- (TD), `z_p z_q`, `p < q ≤ N-1` both even:
`↓[p, 0], x₁, ↓[2N-1, N], x₀, ↑[p+1, q-1], ↓[N-1, q]`. -/
theorem D3 {a b : ℤ} (h0 : -(i : ℤ) ≤ a) (h1 : a < b) (h2 : b ≤ i) (pa : (a + i) % 2 = 0)
    (pb : (b + i) % 2 = 0) : (JJ k j (r + 1)).Adj (cv (by omega) a) (cv (by omega) b) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := r) ⟨a, false, (a + i + 1).toNat⟩
    [⟨3 * (i : ℤ) + 3, false, 2 * i + 3⟩, ⟨a + 1, true, (b - a - 1).toNat⟩,
      ⟨(i : ℤ), false, ((i : ℤ) - b + 1).toNat⟩]
    (-(i : ℤ)) a b (by blk_tac) (by blk_tac) (by blk_tac) (by blk_tac) ?_ (by blk_tac) (by blk_tac)
  jumps <;> exact adjDH hk2 H (by unfold DHP; omega)

/-- (TD), `z_p z_q`, `p < q ≤ N-1` both odd:
`↑[p, q-1], ↓[2N-1, N], x₀, ↑[0, p-1], x₁, ↓[N-1, q]`. -/
theorem D4 {a b : ℤ} (h0 : -(i : ℤ) ≤ a) (h1 : a < b) (h2 : b ≤ i) (pa : (a + i) % 2 = 1)
    (pb : (b + i) % 2 = 1) : (JJ k j (r + 1)).Adj (cv (by omega) a) (cv (by omega) b) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := r) ⟨a, true, (b - a).toNat⟩
    [⟨3 * (i : ℤ) + 2, false, 2 * i + 2⟩, ⟨-(i : ℤ), true, (a + i).toNat⟩,
      ⟨3 * (i : ℤ) + 3, true, 1⟩, ⟨(i : ℤ), false, ((i : ℤ) - b + 1).toNat⟩]
    (-(i : ℤ)) a b (by blk_tac) (by blk_tac) (by blk_tac) (by blk_tac) ?_ (by blk_tac) (by blk_tac)
  jumps <;> exact adjDH hk2 H (by unfold DHP; omega)

/-- (TD), `z_p z_q`, `1 ≤ p ≤ N-1 < q` both even:
`↑[p, N-1], x₀, ↑[N, q-1], ↑[0, p-1], x₁, ↓[2N-1, q]`. -/
theorem D5a {a b : ℤ} (h0 : 1 - (i : ℤ) ≤ a) (h1 : a ≤ i) (h2 : (i : ℤ) + 3 ≤ b)
    (h3 : b ≤ 3 * (i : ℤ) + 1) (pa : (a + i) % 2 = 0) (pb : (b + i) % 2 = 1) :
    (JJ k j (r + 1)).Adj (cv (by omega) a) (cv (by omega) b) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := r) ⟨a, true, (b - a).toNat⟩
    [⟨-(i : ℤ), true, (a + i).toNat⟩, ⟨3 * (i : ℤ) + 3, true, 1⟩,
      ⟨3 * (i : ℤ) + 2, false, (3 * (i : ℤ) + 3 - b).toNat⟩]
    (-(i : ℤ)) a b (by blk_tac) (by blk_tac) (by blk_tac) (by blk_tac) ?_ (by blk_tac) (by blk_tac)
  jumps <;> exact adjDH hk2 H (by unfold DHP; omega)

/-- (TD), `z_0 z_q`, `N-1 < q` even: `↑[0, N-1], x₀, ↑[N, q-1], x₁, ↓[2N-1, q]`. -/
theorem D5b {b : ℤ} (h2 : (i : ℤ) + 3 ≤ b) (h3 : b ≤ 3 * (i : ℤ) + 1) (pb : (b + i) % 2 = 1) :
    (JJ k j (r + 1)).Adj (cv (by omega) (-(i : ℤ))) (cv (by omega) b) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := r) ⟨-(i : ℤ), true, (b + i).toNat⟩
    [⟨3 * (i : ℤ) + 3, false, (3 * (i : ℤ) + 4 - b).toNat⟩]
    (-(i : ℤ)) (-(i : ℤ)) b (by blk_tac) (by blk_tac) (by blk_tac) (by blk_tac) ?_ (by blk_tac)
    (by blk_tac)
  jumps <;> exact adjDH hk2 H (by unfold DHP; omega)

/-- **Terminal step TD.** From `DH` in `J_r`, `J_{r+1}` is complete. -/
theorem stepD : JJ k j (r + 1) = ⊤ := by
  have hk2 : 2 ≤ k := by omega
  have hk : 0 < k := by omega
  have hjk' : j < k := by omega
  -- both in A, equal colour
  have hA : ∀ x y : ℤ, -(i : ℤ) ≤ x → x < y → y ≤ i → (x + y) % 2 = 0 →
      (JJ k j (r + 1)).Adj (cv hk x) (cv hk y) := by
    intro x y h0 h1 h2 hp
    rcases Int.emod_two_eq_zero_or_one (x + i) with h | h
    · exact D3 hk5 hi hj hjk H h0 h1 h2 h (by omega)
    · exact D4 hk5 hi hj hjk H h0 h1 h2 h (by omega)
  -- across, equal colour, the index in A even
  have hC : ∀ x y : ℤ, -(i : ℤ) ≤ x → x ≤ i → (i : ℤ) + 2 ≤ y → y ≤ 3 * (i : ℤ) + 2 →
      (x + y) % 2 = 1 → (x + i) % 2 = 0 → (JJ k j (r + 1)).Adj (cv hk x) (cv hk y) := by
    intro x y h0 h1 h2 h3 hp he
    rcases (by omega : x = -(i : ℤ) ∨ 1 - (i : ℤ) ≤ x) with hx | hx
    · rw [hx]; exact D5b hk5 hi hj hjk H (by omega) (by omega) (by omega)
    · exact D5a hk5 hi hj hjk H hx h1 (by omega) (by omega) he (by omega)
  have main : ∀ x y : ℤ, -(i : ℤ) ≤ x → x < y → y ≤ 3 * (i : ℤ) + 3 →
      (JJ k j (r + 1)).Adj (cv hk x) (cv hk y) := by
    intro x y hx0 hlt hy1
    by_cases hl : DHP i x y
    · exact JJ_mono (H x y hl)
    unfold DHP at hl
    rcases (by omega : (y ≤ i ∧ (x + y) % 2 = 0) ∨ ((i : ℤ) + 2 ≤ x ∧ (x + y) % 2 = 0) ∨
        (x = i ∧ y = (i : ℤ) + 2) ∨ (x = -(i : ℤ) ∧ y = 3 * (i : ℤ) + 2) ∨
        (x ≤ i ∧ (i : ℤ) + 2 ≤ y ∧ y ≤ 3 * (i : ℤ) + 2 ∧ (x + y) % 2 = 1)) with h | h | h | h | h
    · exact hA x y hx0 hlt h.1 h.2
    · -- both in B: by σ from A
      have := hA ((j : ℤ) - y) ((j : ℤ) - x) (by omega) (by omega) (by omega) (by omega)
      exact (JJ_sig' hk2 hjk' (r + 1) this (by ring) (by ring)).symm
    · rw [h.1, h.2]; exact D1 hk5 hi hj hjk H
    · rw [h.1, h.2]; exact (D2 hk5 hi hj hjk H).symm
    · rcases Int.emod_two_eq_zero_or_one (x + i) with he | ho
      · exact hC x y hx0 h.1 h.2.1 h.2.2.1 h.2.2.2 he
      · have := hC ((j : ℤ) - y) ((j : ℤ) - x) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega)
        exact (JJ_sig' hk2 hjk' (r + 1) this (by ring) (by ring)).symm
  ext u v
  simp only [top_adj]
  refine ⟨fun h => (JJ k j (r + 1)).ne_of_adj h, fun huv => ?_⟩
  obtain ⟨x, hx0, hx1, rfl⟩ := exists_cv hk u (-(i : ℤ))
  obtain ⟨y, hy0, hy1, rfl⟩ := exists_cv hk v (-(i : ℤ))
  have hxy : x ≠ y := fun e => huv (by rw [e])
  rcases (by omega : x < y ∨ y < x) with hlt | hlt
  · exact main x y hx0 hlt (by omega)
  · exact (main y x hy0 hlt (by omega)).symm

end StepD

/-- **Even chord theorem, `j = k/2` even.** -/
theorem chord_half (hk6 : 6 ≤ k) {j : ℕ} (hj4 : 4 ≤ j) (hje : j % 2 = 0) (hjk : 2 * j = k) :
    JJ k j (j / 2 + 1) = ⊤ := by
  have hk5 : 5 ≤ k := by omega
  have hB := Wk.Bip_chain hk5 (j := j) hj4 hjk.le (j / 2 - 2) (by omega)
  rw [show 1 + (j / 2 - 2) = j / 2 - 1 by omega] at hB
  have hD := stepP_dh hk5 (i := j / 2 - 1) (by omega) (by omega) hjk hB
  have := stepD hk5 (i := j / 2 - 1) (by omega) (by omega) (by omega) hD
  rwa [show j / 2 - 1 + 1 + 1 = j / 2 + 1 by omega] at this

/-! ## The even chord theorem -/

/-- **Even chord theorem, even `j`** (Theorem E3(a)). For even `k ≥ 6` and even `2 ≤ j ≤ k/2`, the
graph after `(k-j)/2 + 1` rounds of the process on `J(k,j)` is complete. -/
theorem chord_theorem_even (hk6 : 6 ≤ k) (hke : k % 2 = 0) {j : ℕ} (hj2 : 2 ≤ j) (hje : j % 2 = 0)
    (hjh : 2 * j ≤ k) : JJ k j ((k - j) / 2 + 1) = ⊤ := by
  rcases (by omega : j = 2 ∨ (4 ≤ j ∧ 2 * j + 2 ≤ k) ∨ (4 ≤ j ∧ 2 * j = k)) with h | h | h
  · subst h; exact chord_two_even hk6 hke
  · exact chord_mid_even hk6 hke h.1 hje h.2
  · have := chord_half hk6 h.1 hje h.2
    rwa [show j / 2 + 1 = (k - j) / 2 + 1 by omega] at this

/-- In particular `J(k,j)` with `j` even is complete after `k/2` rounds. -/
theorem chord_le_half (hk6 : 6 ≤ k) (hke : k % 2 = 0) {j : ℕ} (hj2 : 2 ≤ j) (hje : j % 2 = 0)
    (hjh : 2 * j ≤ k) : JJ k j (k / 2) = ⊤ := by
  have h := proc_mono k (Jg k j) (show (k - j) / 2 + 1 ≤ k / 2 by omega)
  have e := chord_theorem_even hk6 hke hj2 hje hjh
  unfold JJ at e ⊢
  rw [e] at h
  exact top_le_iff.mp h

/-- For odd `j`, every pair with odd index sum is an edge after `k/2 - 1` rounds. -/
theorem chord_bip_le (hk6 : 6 ≤ k) (hke : k % 2 = 0) {j : ℕ} (hj3 : 3 ≤ j) (hjo : j % 2 = 1)
    (hjh : 2 * j ≤ k) (u v : Fin k) (huv : (u.val + v.val) % 2 = 1) :
    (JJ k j (k / 2 - 1)).Adj u v :=
  proc_mono k (Jg k j) (show (k - j) / 2 + 1 ≤ k / 2 - 1 by omega) (chord_bip hk6 hke hj3 hjo hjh u v huv)

end Cycbp
