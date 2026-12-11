/-
# Theorem E7: opposite sides around a k-cycle

Source: CT-EVEN, FINDINGS R1.6 (Lemma E7.2 and Theorem E7), in the bipartite setting in which it is
used: `T` has a proper 2-colouring `c`, and after one round `T_1` contains a `k`-cycle `cyc`.

`adj_of_cycle`: if some vertex off the cycle is adjacent to it in `T_1`, and each of `x`, `y` is
on the cycle or is adjacent in `T_2` to a vertex of the cycle, and `c x ≠ c y`, then `xy` is an edge
of `T_ρ` with `ρ = max (m + 2) (q + 3)`, for any `m ≥ ⌊k/4⌋` and `q ≥ 1` with `k ≤ 8q + 6`.
(With `m = ⌊k/4⌋`, `q = ⌈⌊k/4⌋/2⌉` this is round `T_k + 1` of the source.)

The parities ("phases") of the source are read off the colouring: every edge of `T_r` joins the two
colours (`proc_coloring`).

Status: 0 `sorry`, 0 `axiom`.
-/
import CycbpEven.Cycle
import CycbpEven.TheoremD
import FMS1.Support.Even.Upper.BipPres

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

section Moves

variable {T : SimpleGraph V} {k : ℕ} {cyc : ℕ → V}

theorem IsCyc.at_round (hc : IsCyc (proc k T 1) k cyc) {r : ℕ} (hr : 1 ≤ r) :
    IsCyc (proc k T r) k cyc :=
  hc.mono (proc_mono k T hr)

/-- Two-step, upwards: `u — cyc j` at round `r` gives `u — cyc (j + 2t)` at round `r + t`. -/
theorem ts_up (hc : IsCyc (proc k T 1) k cyc) (hk : 2 ≤ k) {u : V} (hu : ∀ i, u ≠ cyc i) {r : ℕ}
    (hr : 1 ≤ r) {j : ℕ} (h : (proc k T r).Adj u (cyc j)) :
    ∀ t, (proc k T (r + t)).Adj u (cyc (j + 2 * t))
  | 0 => h
  | t + 1 => by
    have ih := ts_up hc hk hu hr h t
    have hc' := hc.at_round (r := r + t) (by omega)
    have e : cyc (j + 2 * t + 2 + (k - 2)) = cyc (j + 2 * t) := by
      rw [show j + 2 * t + 2 + (k - 2) = j + 2 * t + k by omega, hc.per]
    have hp := hc'.path_to hk hu (i := j + 2 * t + 2) (by rw [e]; exact ih)
    exact (adj_succ_of_hasKPath hp (fun e' => hu _ e'.symm)).symm

/-- Two-step, downwards: `u — cyc (j + 2t)` at round `r` gives `u — cyc j` at round `r + t`. -/
theorem ts_down (hc : IsCyc (proc k T 1) k cyc) (hk : 2 ≤ k) {u : V} (hu : ∀ i, u ≠ cyc i)
    {r : ℕ} (hr : 1 ≤ r) :
    ∀ (t j : ℕ), (proc k T r).Adj u (cyc (j + 2 * t)) → (proc k T (r + t)).Adj u (cyc j)
  | 0, _, h => h
  | t + 1, j, h => by
    have ih := ts_down hc hk hu hr t (j + 2)
      (by rw [show j + 2 + 2 * t = j + 2 * (t + 1) by omega]; exact h)
    have hc' := hc.at_round (r := r + t) (by omega)
    have hp := hc'.path_from hk hu ih
    rw [show j + 2 + (k - 2) = j + k by omega, hc.per] at hp
    exact adj_succ_of_hasKPath hp (hu _)

/-- Bridge with difference `+3`. -/
theorem bridge3 (hc : IsCyc (proc k T 1) k cyc) (hk : 3 ≤ k) {u v : V} (hu : ∀ i, u ≠ cyc i)
    (hv : ∀ i, v ≠ cyc i) (huv : u ≠ v) {r : ℕ} (hr : 1 ≤ r) {a : ℕ}
    (hua : (proc k T r).Adj u (cyc a)) (hva : (proc k T r).Adj v (cyc (a + 3))) :
    (proc k T (r + 1)).Adj u v := by
  have hc' := hc.at_round hr
  have e : cyc (a + 3 + (k - 3)) = cyc a := by
    rw [show a + 3 + (k - 3) = a + k by omega, hc.per]
  have hp := hc'.path_bridge hk hv hu (Ne.symm huv) hva (by rw [e]; exact hua)
  exact (adj_succ_of_hasKPath hp (Ne.symm huv)).symm

/-- Case (C), normalised: `x — cyc p`, `y — cyc (p + D)` with `D` odd, `D ≤ k/2`. -/
theorem bridge_core (hc : IsCyc (proc k T 1) k cyc) (hk : 6 ≤ k) {x y : V}
    (hx : ∀ i, x ≠ cyc i) (hy : ∀ i, y ≠ cyc i) (hxy : x ≠ y) {r : ℕ} (hr : 1 ≤ r) {p D : ℕ}
    (hxp : (proc k T r).Adj x (cyc p)) (hyp : (proc k T r).Adj y (cyc (p + D)))
    (hD : D % 2 = 1) (hDk : 2 * D ≤ k) {q : ℕ} (hq1 : 1 ≤ q) (hq : k ≤ 8 * q + 6) :
    (proc k T (r + q + 1)).Adj x y := by
  by_cases hD1 : D = 1
  · subst hD1
    have h1 := ts_up hc (by omega) hy hr hyp 1
    rw [show p + 1 + 2 * 1 = p + 3 by omega] at h1
    exact bridge3 hc (by omega) hx hy hxy (by omega) (proc_mono k T (by omega) hxp)
      (proc_mono k T (by omega) h1)
  · obtain ⟨e, he⟩ : ∃ e, D = 2 * e + 3 := ⟨(D - 3) / 2, by omega⟩
    have h1 := ts_up hc (by omega) hx hr hxp (e - e / 2)
    have h2 := ts_down hc (by omega) hy hr (e / 2) (p + D - 2 * (e / 2))
      (by rw [show p + D - 2 * (e / 2) + 2 * (e / 2) = p + D by omega]; exact hyp)
    rw [show p + D - 2 * (e / 2) = p + 2 * (e - e / 2) + 3 by omega] at h2
    exact bridge3 hc (by omega) hx hy hxy (by omega) (proc_mono k T (by omega) h1)
      (proc_mono k T (by omega) h2)

/-- Case (C): two vertices off the cycle, adjacent to cycle vertices of different parities. -/
theorem evenCaseC (hc : IsCyc (proc k T 1) k cyc) (hk : 6 ≤ k) (hkev : k % 2 = 0) {x y : V}
    (hx : ∀ i, x ≠ cyc i) (hy : ∀ i, y ≠ cyc i) (hxy : x ≠ y) {r : ℕ} (hr : 1 ≤ r) {A B : ℕ}
    (hxA : (proc k T r).Adj x (cyc A)) (hyB : (proc k T r).Adj y (cyc B))
    (hpar : A % 2 ≠ B % 2) {q : ℕ} (hq1 : 1 ≤ q) (hq : k ≤ 8 * q + 6) :
    (proc k T (r + q + 1)).Adj x y := by
  have h2k : 2 ∣ k := Nat.dvd_of_mod_eq_zero hkev
  have hA := Nat.mod_mod_of_dvd A h2k
  have hB := Nat.mod_mod_of_dvd B h2k
  have hAk : A % k < k := Nat.mod_lt _ (by omega)
  have hBk : B % k < k := Nat.mod_lt _ (by omega)
  rw [hc.mod A] at hxA
  rw [hc.mod B] at hyB
  obtain ⟨A0, hA0⟩ : ∃ A0, A0 = A % k := ⟨_, rfl⟩
  obtain ⟨B0, hB0⟩ : ∃ B0, B0 = B % k := ⟨_, rfl⟩
  rw [← hA0] at hxA hA hAk
  rw [← hB0] at hyB hB hBk
  have hxA' : (proc k T r).Adj x (cyc (A0 + k)) := by rw [hc.per]; exact hxA
  have hyB' : (proc k T r).Adj y (cyc (B0 + k)) := by rw [hc.per]; exact hyB
  rcases lt_trichotomy A0 B0 with h | h | h
  · by_cases hD : 2 * (B0 - A0) ≤ k
    · exact bridge_core hc hk hx hy hxy hr hxA
        (by rw [show A0 + (B0 - A0) = B0 by omega]; exact hyB) (by omega) hD hq1 hq
    · exact (bridge_core hc hk hy hx (Ne.symm hxy) hr hyB
        (by rw [show B0 + (A0 + k - B0) = A0 + k by omega]; exact hxA') (by omega) (by omega)
        hq1 hq).symm
  · omega
  · by_cases hD : 2 * (A0 - B0) ≤ k
    · exact (bridge_core hc hk hy hx (Ne.symm hxy) hr hyB
        (by rw [show B0 + (A0 - B0) = A0 by omega]; exact hxA) (by omega) hD hq1 hq).symm
    · exact bridge_core hc hk hx hy hxy hr hxA
        (by rw [show A0 + (B0 + k - A0) = B0 + k by omega]; exact hyB') (by omega) (by omega)
        hq1 hq

/-- Case (B): a vertex off the cycle reaches every cycle vertex of the right parity. -/
theorem evenCaseB (hc : IsCyc (proc k T 1) k cyc) (hk : 4 ≤ k) (hkev : k % 2 = 0) {x : V}
    (hx : ∀ i, x ≠ cyc i) {r : ℕ} (hr : 1 ≤ r) {A a' : ℕ}
    (hxA : (proc k T r).Adj x (cyc A)) (hpar : A % 2 = a' % 2) {m : ℕ} (hm : k / 4 ≤ m) :
    (proc k T (r + m)).Adj x (cyc a') := by
  have h2k : 2 ∣ k := Nat.dvd_of_mod_eq_zero hkev
  have hA := Nat.mod_mod_of_dvd A h2k
  have hB := Nat.mod_mod_of_dvd a' h2k
  have hAk : A % k < k := Nat.mod_lt _ (by omega)
  have hBk : a' % k < k := Nat.mod_lt _ (by omega)
  rw [hc.mod A] at hxA
  rw [hc.mod a']
  obtain ⟨A0, hA0⟩ : ∃ A0, A0 = A % k := ⟨_, rfl⟩
  obtain ⟨B0, hB0⟩ : ∃ B0, B0 = a' % k := ⟨_, rfl⟩
  rw [← hA0] at hxA hA hAk
  rw [← hB0] at hB hBk ⊢
  have hxA' : (proc k T r).Adj x (cyc (A0 + k)) := by rw [hc.per]; exact hxA
  rcases Nat.le_total A0 B0 with h | h
  · by_cases hD : 2 * (B0 - A0) ≤ k
    · have h1 := ts_up hc (by omega) hx hr hxA ((B0 - A0) / 2)
      rw [show A0 + 2 * ((B0 - A0) / 2) = B0 by omega] at h1
      exact proc_mono k T (by omega) h1
    · have h1 := ts_down hc (by omega) hx hr ((A0 + k - B0) / 2) B0
        (by rw [show B0 + 2 * ((A0 + k - B0) / 2) = A0 + k by omega]; exact hxA')
      exact proc_mono k T (by omega) h1
  · by_cases hD : 2 * (A0 - B0) ≤ k
    · have h1 := ts_down hc (by omega) hx hr ((A0 - B0) / 2) B0
        (by rw [show B0 + 2 * ((A0 - B0) / 2) = A0 by omega]; exact hxA)
      exact proc_mono k T (by omega) h1
    · have h1 := ts_up hc (by omega) hx hr hxA ((B0 + k - A0) / 2)
      rw [show A0 + 2 * ((B0 + k - A0) / 2) = B0 + k by omega, hc.per] at h1
      exact proc_mono k T (by omega) h1

/-- Case (A): two cycle vertices of different parities, with the help of a vertex `w` off the
cycle that is adjacent to `cyc s0`. -/
theorem evenCaseA (hc : IsCyc (proc k T 1) k cyc) (hk : 4 ≤ k) (hkev : k % 2 = 0) {w : V}
    (hw : ∀ i, w ≠ cyc i) {r : ℕ} (hr : 1 ≤ r) {s0 : ℕ} (hws : (proc k T r).Adj w (cyc s0))
    {a a' : ℕ} (ha : a % 2 ≠ s0 % 2) (ha' : a' % 2 = s0 % 2) {m : ℕ} (hm : k / 4 ≤ m) :
    (proc k T (r + m + 1)).Adj (cyc a) (cyc a') := by
  have h2k : 2 ∣ k := Nat.dvd_of_mod_eq_zero hkev
  have hA := Nat.mod_mod_of_dvd a h2k
  have hB := Nat.mod_mod_of_dvd a' h2k
  have hAk : a % k < k := Nat.mod_lt _ (by omega)
  have hBk : a' % k < k := Nat.mod_lt _ (by omega)
  rw [hc.mod a, hc.mod a']
  obtain ⟨A0, hA0⟩ : ∃ A0, A0 = a % k := ⟨_, rfl⟩
  obtain ⟨B0, hB0⟩ : ∃ B0, B0 = a' % k := ⟨_, rfl⟩
  rw [← hA0] at hA hAk ⊢
  rw [← hB0] at hB hBk ⊢
  have hcm := hc.at_round (r := r + m) (by omega)
  have hne : cyc A0 ≠ cyc B0 := fun e => by
    have := hc.inj2 (by omega) (by omega) e
    omega
  have hw0 : (proc k T (r + m)).Adj w (cyc (A0 + k - 1)) :=
    evenCaseB hc hk hkev hw hr hws (by omega) hm
  rcases lt_trichotomy A0 B0 with h | h | h
  · by_cases hg : B0 = A0 + 1
    · rw [hg]
      exact proc_mono k T (by omega) (hc.adj A0)
    · have hw1 : (proc k T (r + m)).Adj w (cyc (A0 + k - 1 + (B0 - A0 - 1))) :=
        evenCaseB hc hk hkev hw hr hws (by omega) hm
      have hp := hcm.path_chord hw (u0 := A0 + k - 1) (g := B0 - A0 - 1) (by omega) (by omega)
        hw0 hw1
      rw [show A0 + k - 1 + 1 = A0 + k by omega,
        show A0 + k - 1 + (B0 - A0 - 1) + 2 = B0 + k by omega, hc.per, hc.per] at hp
      exact adj_succ_of_hasKPath hp hne
  · omega
  · by_cases hg : A0 = B0 + k - 1
    · have e : cyc B0 = cyc (A0 + 1) := by
        rw [show A0 + 1 = B0 + k by omega, hc.per]
      rw [e]
      exact proc_mono k T (by omega) (hc.adj A0)
    · have hw1 : (proc k T (r + m)).Adj w (cyc (A0 + k - 1 + (B0 + k - A0 - 1))) :=
        evenCaseB hc hk hkev hw hr hws (by omega) hm
      have hp := hcm.path_chord hw (u0 := A0 + k - 1) (g := B0 + k - A0 - 1) (by omega)
        (by omega) hw0 hw1
      rw [show A0 + k - 1 + 1 = A0 + k by omega,
        show A0 + k - 1 + (B0 + k - A0 - 1) + 2 = B0 + k + k by omega, hc.per, hc.per,
        hc.per] at hp
      exact adj_succ_of_hasKPath hp hne

end Moves

/-- **Theorem E7** in the form used for trees (CT-EVEN, FINDINGS R1.6). -/
theorem adj_of_cycle {T : SimpleGraph V} (c : T.Coloring Bool) {k : ℕ} (hk : 6 ≤ k)
    (heven : Even k) {cyc : ℕ → V} (hc : IsCyc (proc k T 1) k cyc) {w : V}
    (hw : ∀ i, w ≠ cyc i) {s0 : ℕ} (hws : (proc k T 1).Adj w (cyc s0)) {x y : V}
    (hx : (∃ i, x = cyc i) ∨ ((∀ i, x ≠ cyc i) ∧ ∃ A, (proc k T 2).Adj x (cyc A)))
    (hy : (∃ i, y = cyc i) ∨ ((∀ i, y ≠ cyc i) ∧ ∃ A, (proc k T 2).Adj y (cyc A)))
    (hxy : c x ≠ c y) {m q : ℕ} (hm : k / 4 ≤ m) (hq1 : 1 ≤ q) (hq : k ≤ 8 * q + 6) :
    (proc k T (max (m + 2) (q + 3))).Adj x y := by
  have hkev : k % 2 = 0 := Nat.even_iff.mp heven
  have hcol : ∀ r a b, (proc k T r).Adj a b → c a ≠ c b := fun r => proc_coloring heven c r
  have hcc : ∀ i, c (cyc i) ≠ c (cyc (i + 1)) := fun i => hcol 1 _ _ (hc.adj i)
  have hpar : ∀ i j, c (cyc i) = c (cyc j) ↔ i % 2 = j % 2 := fun i j =>
    same_color_pathFn (k := i + j + 1) (fun t _ => hcc t) (by omega) (by omega)
  have hle1 : m + 2 ≤ max (m + 2) (q + 3) := le_max_left _ _
  have hle2 : q + 3 ≤ max (m + 2) (q + 3) := le_max_right _ _
  have bne : ∀ {p q' r' : Bool}, p ≠ q' → q' ≠ r' → p = r' := by
    intro p q' r'
    cases p <;> cases q' <;> cases r' <;> simp
  rcases hx with ⟨a, rfl⟩ | ⟨hxoff, A, hxA⟩ <;> rcases hy with ⟨a', rfl⟩ | ⟨hyoff, B, hyB⟩
  · -- both on the cycle
    have hpa : a % 2 ≠ a' % 2 := fun e => hxy ((hpar a a').mpr e)
    by_cases ha : a % 2 = s0 % 2
    · exact (proc_mono k T (by omega)
        (evenCaseA hc (by omega) hkev hw (le_refl 1) hws (a := a') (a' := a) (by omega) ha hm)).symm
    · exact proc_mono k T (by omega)
        (evenCaseA hc (by omega) hkev hw (le_refl 1) hws (a := a) (a' := a') ha (by omega) hm)
  · -- `x` on the cycle, `y` off
    have h1 : c (cyc B) = c (cyc a) := bne (Ne.symm (hcol 2 _ _ hyB)) (Ne.symm hxy)
    exact (proc_mono k T (by omega)
      (evenCaseB hc (by omega) hkev hyoff (by omega : 1 ≤ 2) hyB ((hpar B a).mp h1) hm)).symm
  · -- `x` off, `y` on the cycle
    have h1 : c (cyc A) = c (cyc a') := bne (Ne.symm (hcol 2 _ _ hxA)) hxy
    exact proc_mono k T (by omega)
      (evenCaseB hc (by omega) hkev hxoff (by omega : 1 ≤ 2) hxA ((hpar A a').mp h1) hm)
  · -- both off the cycle
    have hne : x ≠ y := fun e => hxy (by rw [e])
    have hAB : A % 2 ≠ B % 2 := fun e => by
      have h1 : c (cyc A) = c (cyc B) := (hpar A B).mpr e
      have h2 : c x = c y := by
        have hxA' := hcol 2 _ _ hxA
        have hyB' := hcol 2 _ _ hyB
        revert hxA' hyB' h1
        cases c x <;> cases c y <;> cases c (cyc A) <;> cases c (cyc B) <;> simp
      exact hxy h2
    exact proc_mono k T (by omega)
      (evenCaseC hc hk hkev hxoff hyoff hne (by omega : 1 ≤ 2) hxA hyB hAB hq1 hq)

end Cycbp
