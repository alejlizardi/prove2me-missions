/-
# `k = 4`: Theorem K4.1 (statements S(i) and T(i) on two-path structures)

Source: CT-EVEN, `FINDINGS.md`, R1.12 Addendum (k = 4), Theorem K4.1.

A two-path structure is a fold walk `FoldWalk G u L c` with `c < L` (see `FoldSeg.lean`):
`l = c`, `l' = L - 1 - c`, `x = u 0`, `y = u L`.

* S(i): `L` odd, `x ≠ y`, `L ≤ 3^i - 2`  ⟹  `xy ∈ E(G_i)`;
* T(i): `|l - l'| = 2`, `L ≤ 3^i`        ⟹  `xy ∈ E(G_i)`.

`k41_four` proves both for every `i` (for `i = 0` they are vacuous) by the simultaneous induction
of the source: the generic split (G) (`K41.generic`), and the case analysis of the step for S
(`K41.S_step`: `L ≤ c - 2`; `l' = 0`; Case 1 `l' ≥ c`; Case 2 `l' ≤ c - 1`, `l ≥ 2c`; Case 3) and
for T (`K41.T_step`). The symmetry "say `l ≥ l'`" is `FoldWalk.rev`.

Deviation: the source's S(i) does not say that `L` is odd; it uses it ("L is odd, so `l - l'` is
even"), and S(i) is false for even `L`. Here `Odd L` is a hypothesis of S(i).

Status: 0 `sorry`, 0 `axiom`.
-/
import CycbpEven.Four.FoldSeg

namespace Cycbp

open SimpleGraph

universe u

namespace K41

variable {V : Type u} {G : SimpleGraph V}

/-- S(i). -/
def SF (G : SimpleGraph V) (i : ℕ) : Prop :=
  ∀ (u : ℕ → V) (L c : ℕ), FoldWalk G u L c → c < L → L % 2 = 1 → u 0 ≠ u L → L + 2 ≤ 3 ^ i →
    (proc 4 G i).Adj (u 0) (u L)

/-- T(i). -/
def TF (G : SimpleGraph V) (i : ℕ) : Prop :=
  ∀ (u : ℕ → V) (L c : ℕ), FoldWalk G u L c → c < L → (L - 1 - c + 2 = c ∨ c + 2 = L - 1 - c) →
    L ≤ 3 ^ i → (proc 4 G i).Adj (u 0) (u L)

theorem SF.seg {i : ℕ} (hS : SF G i) {u : ℕ → V} {L c : ℕ} (hf : FoldWalk G u L c) {s e : ℕ}
    (hs : s ≤ c) (hce : c < e) (he : e ≤ L) (hodd : (e - s) % 2 = 1) (hne : u s ≠ u e)
    (hl : e - s + 2 ≤ 3 ^ i) : (proc 4 G i).Adj (u s) (u e) := by
  have hse : s + (e - s) = e := by omega
  have key := hS (fun t => u (s + t)) (e - s) (c - s) (hf.sub hs he) (by omega) hodd
    (by simp only [Nat.add_zero, hse]; exact hne) hl
  simp only [Nat.add_zero, hse] at key
  exact key

theorem TF.seg {i : ℕ} (hT : TF G i) {u : ℕ → V} {L c : ℕ} (hf : FoldWalk G u L c) {s e : ℕ}
    (hs : s ≤ c) (hce : c < e) (he : e ≤ L) (hd : e - 1 - c + 2 = c - s ∨ c - s + 2 = e - 1 - c)
    (hl : e - s ≤ 3 ^ i) : (proc 4 G i).Adj (u s) (u e) := by
  have hse : s + (e - s) = e := by omega
  have key := hT (fun t => u (s + t)) (e - s) (c - s) (hf.sub hs he) (by omega) (by omega) hl
  simp only [Nat.add_zero, hse] at key
  exact key

theorem three_le_pow {i : ℕ} (hi : 1 ≤ i) : 3 ≤ 3 ^ i :=
  le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hi)

theorem pow_odd (i : ℕ) : 3 ^ i % 2 = 1 := by
  rw [Nat.pow_mod]; norm_num

/-- **(G) Generic split** (uses only Lemma P4): `1 ≤ l' ≤ c - 1`, `l ≤ 2c - 1`, `x ≠ y`. -/
theorem generic {i : ℕ} (hi : 1 ≤ i) {u : ℕ → V} {L c : ℕ} (hf : FoldWalk G u L c) (hcL : c < L)
    (hodd : L % 2 = 1) (hne : u 0 ≠ u L) (hm1 : c + 2 ≤ L) (hm : L ≤ c + 3 ^ i)
    (hl : c + 1 ≤ 2 * 3 ^ i) (hlm : L ≤ 2 * c + 1) : (proc 4 G (i + 1)).Adj (u 0) (u L) := by
  have hC3 := three_le_pow hi
  have hCo := pow_odd i
  set C := 3 ^ i with hC
  rcases Nat.even_or_odd c with ⟨c', hc'⟩ | ⟨c', hc'⟩
  · by_cases hcC : c < C
    · -- witness x, v_{l-1}, v_0, y
      refine hf.witness (p := 1) (q := c) (by omega) (by omega) ?_ ?_ ?_ (by omega) (by omega) hne
      · exact hf.segP hcL (by omega) (by omega) (Or.inr (by omega)) (by omega) (by omega)
      · exact hf.segP hcL (by omega) (by omega) (Or.inr (by omega)) (by omega) (by omega)
      · exact hf.segP hcL (by omega) (by omega) (Or.inl le_rfl) (by omega) (by omega)
    · -- witness x, v_{l-c}, v_0, y
      refine hf.witness (p := C) (q := c) (by omega) (by omega) ?_ ?_ ?_ (by omega) (by omega) hne
      · exact hf.segP hcL (by omega) (by omega) (Or.inr (by omega)) (by omega) (by omega)
      · exact hf.segP hcL (by omega) (by omega) (Or.inr (by omega)) (by omega) (by omega)
      · exact hf.segP hcL (by omega) (by omega) (Or.inl le_rfl) (by omega) (by omega)
  · by_cases hcC : c ≤ C
    · -- witness x, v_0, w_0, y
      refine hf.witness (p := c) (q := c + 1) (by omega) (by omega) ?_ ?_ ?_ (by omega) (by omega)
        hne
      · exact hf.segP hcL (by omega) (by omega) (Or.inr (by omega)) (by omega) (by omega)
      · exact hf.segP hcL (by omega) (by omega) (Or.inr (by omega)) (by omega) (by omega)
      · exact hf.segP hcL (by omega) (by omega) (Or.inl (by omega)) (by omega) (by omega)
    · -- witness x, v_{l-c}, w_0, y
      refine hf.witness (p := C) (q := c + 1) (by omega) (by omega) ?_ ?_ ?_ (by omega) (by omega)
        hne
      · exact hf.segP hcL (by omega) (by omega) (Or.inr (by omega)) (by omega) (by omega)
      · exact hf.segP hcL (by omega) (by omega) (Or.inr (by omega)) (by omega) (by omega)
      · exact hf.segP hcL (by omega) (by omega) (Or.inl (by omega)) (by omega) (by omega)

/-- The step for S, assuming `l ≥ l'`. -/
theorem S_step {i : ℕ} (hi : 1 ≤ i) (hS : SF G i) (hT : TF G i) {u : ℕ → V} {L c : ℕ}
    (hf : FoldWalk G u L c) (hcL : c < L) (hodd : L % 2 = 1) (hne : u 0 ≠ u L)
    (hL : L + 2 ≤ 3 ^ (i + 1)) (hlm : L ≤ 2 * c + 1) : (proc 4 G (i + 1)).Adj (u 0) (u L) := by
  have hC3 := three_le_pow hi
  have hCo := pow_odd i
  have h3 : 3 ^ (i + 1) = 3 * 3 ^ i := by rw [pow_succ]; ring
  set C := 3 ^ i with hC
  by_cases hsmall : L + 2 ≤ C
  · exact proc_mono 4 G (Nat.le_succ i) (hS u L c hf hcL hodd hne hsmall)
  by_cases hm0 : L = c + 1
  · -- `l' = 0`: the walk is a path
    exact hf.segP hcL (s := 0) (e := L) (by omega) le_rfl (Or.inr (by omega)) (by omega)
      (by omega)
  by_cases hm : C + c + 1 ≤ L
  · -- Case 1: `l' ≥ c`
    by_cases heq : u C = u (L - C)
    · have hsym := hf.sym C (L - C) (by omega) (by omega) heq
      refine hf.witness (p := C) (q := L - C + 2) (by omega) (by omega) ?_ ?_ ?_ (by omega)
        (by omega) hne
      · exact hf.segP hcL (by omega) (by omega) (Or.inr (by omega)) (by omega) (by omega)
      · exact hT.seg hf (by omega) (by omega) (by omega) (Or.inr (by omega)) (by omega)
      · exact hf.segP hcL (by omega) (by omega) (Or.inl (by omega)) (by omega) (by omega)
    · refine hf.witness (p := C) (q := L - C) (by omega) (by omega) ?_ ?_ ?_ (by omega)
        (by omega) hne
      · exact hf.segP hcL (by omega) (by omega) (Or.inr (by omega)) (by omega) (by omega)
      · exact hS.seg hf (by omega) (by omega) (by omega) (by omega) heq (by omega)
      · exact hf.segP hcL (by omega) (by omega) (Or.inl (by omega)) (by omega) (by omega)
  by_cases hc2 : 2 * C ≤ c
  · -- Case 2: `l' ≤ c - 1`, `l ≥ 2c`
    by_cases heq : u (2 * C) = u L
    · have hsym := hf.sym (2 * C) L (by omega) le_rfl heq
      refine hf.witness (p := C) (q := 2 * C - 2) (by omega) (by omega) ?_ ?_ ?_ (by omega)
        (by omega) hne
      · exact hf.segP hcL (by omega) (by omega) (Or.inr (by omega)) (by omega) (by omega)
      · exact hf.segP hcL (by omega) (by omega) (Or.inr (by omega)) (by omega) (by omega)
      · exact hT.seg hf (by omega) hcL le_rfl (Or.inl (by omega)) (by omega)
    · refine hf.witness (p := C) (q := 2 * C) (by omega) (by omega) ?_ ?_ ?_ (by omega)
        (by omega) hne
      · exact hf.segP hcL (by omega) (by omega) (Or.inr (by omega)) (by omega) (by omega)
      · exact hf.segP hcL (by omega) (by omega) (Or.inr (by omega)) (by omega) (by omega)
      · exact hS.seg hf (by omega) hcL le_rfl (by omega) heq (by omega)
  · -- Case 3
    exact generic hi hf hcL hodd hne (by omega) (by omega) (by omega) hlm

/-- The step for T, assuming `l = l' + 2`. -/
theorem T_step {i : ℕ} (hi : 1 ≤ i) (hT : TF G i) {u : ℕ → V} {L c : ℕ}
    (hf : FoldWalk G u L c) (hcL : c < L) (hd : L - 1 - c + 2 = c) (hL : L ≤ 3 ^ (i + 1)) :
    (proc 4 G (i + 1)).Adj (u 0) (u L) := by
  have hC3 := three_le_pow hi
  have hCo := pow_odd i
  have h3 : 3 ^ (i + 1) = 3 * 3 ^ i := by rw [pow_succ]; ring
  have hne : u 0 ≠ u L := fun e => by
    have := hf.sym 0 L (by omega) le_rfl e
    omega
  set C := 3 ^ i with hC
  by_cases hsmall : L ≤ C
  · exact proc_mono 4 G (Nat.le_succ i) (hT u L c hf hcL (Or.inl hd) hsmall)
  by_cases hm0 : L = 3
  · exact hf.segP hcL (s := 0) (e := L) (by omega) le_rfl (Or.inr (by omega)) (by omega)
      (by omega)
  by_cases hm : C ≤ L - 1 - c
  · refine hf.witness (p := C) (q := L - C) (by omega) (by omega) ?_ ?_ ?_ (by omega)
      (by omega) hne
    · exact hf.segP hcL (by omega) (by omega) (Or.inr (by omega)) (by omega) (by omega)
    · exact hT.seg hf (by omega) (by omega) (by omega) (Or.inl (by omega)) (by omega)
    · exact hf.segP hcL (by omega) (by omega) (Or.inl (by omega)) (by omega) (by omega)
  · exact generic hi hf hcL (by omega) hne (by omega) (by omega) (by omega) (by omega)

theorem S_succ {i : ℕ} (hi : 1 ≤ i) (hS : SF G i) (hT : TF G i) : SF G (i + 1) := by
  intro u L c hf hcL hodd hne hL
  by_cases hlm : L ≤ 2 * c + 1
  · exact S_step hi hS hT hf hcL hodd hne hL hlm
  · have key := S_step hi hS hT (hf.rev hcL) (by omega) hodd
      (by simp only [Nat.sub_zero, Nat.sub_self]; exact hne.symm) hL (by omega)
    simp only [Nat.sub_zero, Nat.sub_self] at key
    exact key.symm

theorem T_succ {i : ℕ} (hi : 1 ≤ i) (hT : TF G i) : TF G (i + 1) := by
  intro u L c hf hcL hd hL
  rcases hd with hd | hd
  · exact T_step hi hT hf hcL hd hL
  · have key := T_step hi hT (hf.rev hcL) (by omega) (by omega) hL
    simp only [Nat.sub_zero, Nat.sub_self] at key
    exact key.symm

theorem S_one : SF G 1 := by
  intro u L c hf hcL hodd hne hL
  have hL1 : L = 1 := by norm_num at hL; omega
  subst hL1
  exact le_proc 4 G 1 (hf.walk 0 (by omega))

theorem T_one : TF G 1 := by
  intro u L c hf hcL hd hL
  have hL3 : L = 3 := by norm_num at hL; omega
  subst hL3
  exact hf.segP hcL (s := 0) (e := 3) (i := 1) (by omega) le_rfl (by omega) (by omega)
    (by norm_num)

theorem ST_all {i : ℕ} (hi : 1 ≤ i) : SF G i ∧ TF G i := by
  induction i, hi using Nat.le_induction with
  | base => exact ⟨S_one, T_one⟩
  | succ i hi ih => exact ⟨S_succ hi ih.1 ih.2, T_succ hi ih.2⟩

end K41

/-- **Theorem K4.1** (CT-EVEN R1.12, `k = 4`). Let `u` be a two-path structure, i.e. a fold walk
`FoldWalk G u L c` with `c < L`: two paths `u c, u (c-1), …, u 0` and `u (c+1), …, u L` joined by
the edge `u c u (c+1)`, whose only repeated vertices sit at mirror positions `p + q = 2c + 1`. Its
arms have `l = c` and `l' = L - 1 - c` edges.

* S(i): if `L` is odd, `u 0 ≠ u L` and `L + 2 ≤ 3^i`, then `u 0 u L` is an edge of `G_i`;
* T(i): if the arms differ by exactly 2 edges and `L ≤ 3^i`, then `u 0 u L` is an edge of `G_i`. -/
theorem k41_four {V : Type u} (G : SimpleGraph V) (i : ℕ) :
    (∀ (u : ℕ → V) (L c : ℕ), FoldWalk G u L c → c < L → Odd L → u 0 ≠ u L → L + 2 ≤ 3 ^ i →
      (proc 4 G i).Adj (u 0) (u L)) ∧
    (∀ (u : ℕ → V) (L c : ℕ), FoldWalk G u L c → c < L →
      (L - 1 - c + 2 = c ∨ c + 2 = L - 1 - c) → L ≤ 3 ^ i → (proc 4 G i).Adj (u 0) (u L)) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · refine ⟨fun u L c _ _ hodd _ hL => ?_, fun u L c _ hcL hd hL => ?_⟩
    · obtain ⟨m, hm⟩ := hodd
      norm_num at hL
      omega
    · norm_num at hL
      omega
  · obtain ⟨hS, hT⟩ := K41.ST_all (G := G) hi
    exact ⟨fun u L c hf hcL hodd hne hL => hS u L c hf hcL (Nat.odd_iff.mp hodd) hne hL, hT⟩

end Cycbp
