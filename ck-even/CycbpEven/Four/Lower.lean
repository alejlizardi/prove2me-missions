/-
# `k = 4`: the lower bound `rE n 4 ≤ M_{C_4}(n)` for `n ≥ 5` (Theorem K4.2(c), lower half)

Source: CT-EVEN, `FINDINGS.md`, R1.12 Addendum (k = 4), Theorem K4.2(c): "Prop. E6 for n ≥ 7 and the
triangle with two leaves at one vertex for n = 5, 6".

With `r = rE n 4 = ⌈log₃(2n - 4)⌉`:
* `r ≥ 3` (`n ≥ 7`): the path with a triangle `P^Δ` on `ℓ + 3` vertices, `2ℓ = 3^(r-1) - 1`
  (FMS I Theorem 4.3(2), Prop. E6). The pair `v_ℓ w_ℓ` is absent at round `r - 1` (`pd_absent`,
  which needs only `ℓ ≥ k - 1 = 3`); it is present in the final graph because `P^Δ` is connected and
  not bipartite, so its final graph is complete (`nonbip_four_top`). The published route
  (`pd_final_adj`) needs `ℓ ≥ k² = 16`, which fails for `r ≤ 4`; it is not used.
* `r = 2` (`n = 5, 6`): the triangle `0 1 2` with two leaves `3, 4` at `0`: `34` needs two rounds.

Status: 0 `sorry`, 0 `axiom`.
-/
import CycbpEven.Four.Upper
import FMS1.Support.Even.Lower.Absent
import FMS1.Support.Even.Lower.Present
import FMS1.Cycbp.LemmaC
import FMS1.Cycbp.Embed

namespace Cycbp

open SimpleGraph

universe u

namespace Four

/-- In a connected non-bipartite graph, a pair absent at round `T` makes the running time `> T`. -/
theorem lt_runTime_of_absent {W : Type u} [Fintype W] (H : SimpleGraph W) (hconn : H.Connected)
    (hnb : ¬ H.Colorable 2) {a b : W} (hab : a ≠ b) {T : ℕ} (hT : ¬ (proc 4 H T).Adj a b) :
    T < runTime 4 H :=
  lt_runTime_of_adj hT (t := Nat.clog 3 (2 * Fintype.card W - 4))
    (by rw [nonbip_four_top H hconn hnb, top_adj]; exact hab)

/-! ### `P^Δ` is connected and not bipartite -/

theorem pdPi_lo {ℓ a : ℕ} (h : a ≤ ℓ) : pdPi ℓ a = a := by unfold pdPi; simp [h]

theorem pdPi_w0 (ℓ : ℕ) : pdPi ℓ (ℓ + 1) = 0 := by unfold pdPi; simp

theorem pdPi_wl (ℓ : ℕ) : pdPi ℓ (ℓ + 2) = ℓ := by unfold pdPi; simp

theorem pd_not_colorable {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : ¬ (PD ℓ).Colorable 2 := by
  rintro ⟨c⟩
  have h01 : (PD ℓ).Adj (pdMk ℓ 0) (pdMk ℓ 1) :=
    pd_adj_mk (by omega) (by omega) (by omega) (by rw [pdPi_lo (by omega), pdPi_lo hℓ]; omega)
  have h12 : (PD ℓ).Adj (pdMk ℓ 1) (pdMk ℓ (ℓ + 1)) :=
    pd_adj_mk (by omega) (by omega) (by omega) (by rw [pdPi_lo hℓ, pdPi_w0]; omega)
  have h02 : (PD ℓ).Adj (pdMk ℓ 0) (pdMk ℓ (ℓ + 1)) :=
    pd_adj_mk (by omega) (by omega) (by omega) (by rw [pdPi_lo (by omega), pdPi_w0]; omega)
  have e1 : (c (pdMk ℓ 0)).val ≠ (c (pdMk ℓ 1)).val := fun e => c.valid h01 (Fin.ext e)
  have e2 : (c (pdMk ℓ 1)).val ≠ (c (pdMk ℓ (ℓ + 1))).val := fun e => c.valid h12 (Fin.ext e)
  have e3 : (c (pdMk ℓ 0)).val ≠ (c (pdMk ℓ (ℓ + 1))).val := fun e => c.valid h02 (Fin.ext e)
  have b1 := (c (pdMk ℓ 0)).isLt
  have b2 := (c (pdMk ℓ 1)).isLt
  have b3 := (c (pdMk ℓ (ℓ + 1))).isLt
  omega

theorem pd_connected {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : (PD ℓ).Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨pdMk ℓ 0, fun x => ?_⟩
  have hv : ∀ j, j ≤ ℓ → (PD ℓ).Reachable (pdMk ℓ 0) (pdMk ℓ j) := by
    intro j
    induction j with
    | zero => intro _; exact Reachable.refl _
    | succ j ih =>
      intro hj
      refine (ih (by omega)).trans (Adj.reachable ?_)
      exact pd_adj_mk (by omega) (by omega) (by omega)
        (by rw [pdPi_lo (by omega), pdPi_lo hj]; omega)
  have hx : x = pdMk ℓ x.val := Fin.ext (by simp [pdMk]; omega)
  rw [hx]
  rcases (by omega : x.val ≤ ℓ ∨ x.val = ℓ + 1 ∨ x.val = ℓ + 2) with h | h | h
  · exact hv _ h
  · rw [h]
    exact Adj.reachable (pd_adj_mk (by omega) (by omega) (by omega)
      (by rw [pdPi_lo (by omega), pdPi_w0]; omega))
  · rw [h]
    refine (hv (ℓ - 1) (by omega)).trans (Adj.reachable ?_)
    exact pd_adj_mk (by omega) (by omega) (by omega) (by rw [pdPi_lo (by omega), pdPi_wl]; omega)

/-! ### The triangle with two leaves -/

/-- The triangle `0 1 2` with two leaves `3, 4` at `0`. -/
def tri2 : SimpleGraph (Fin 5) where
  Adj x y := x ≠ y ∧ (x.val = 0 ∨ y.val = 0 ∨ (x.val ≤ 2 ∧ y.val ≤ 2))
  symm := ⟨fun x y h => ⟨h.1.symm, by omega⟩⟩
  loopless := ⟨fun x h => h.1 rfl⟩

theorem tri2_adj {x y : Fin 5} :
    tri2.Adj x y ↔ x ≠ y ∧ (x.val = 0 ∨ y.val = 0 ∨ (x.val ≤ 2 ∧ y.val ≤ 2)) := Iff.rfl

theorem tri2_not_colorable : ¬ tri2.Colorable 2 := by
  rintro ⟨c⟩
  have h01 : tri2.Adj 0 1 := by rw [tri2_adj]; decide
  have h12 : tri2.Adj 1 2 := by rw [tri2_adj]; decide
  have h02 : tri2.Adj 0 2 := by rw [tri2_adj]; decide
  have e1 : (c 0).val ≠ (c 1).val := fun e => c.valid h01 (Fin.ext e)
  have e2 : (c 1).val ≠ (c 2).val := fun e => c.valid h12 (Fin.ext e)
  have e3 : (c 0).val ≠ (c 2).val := fun e => c.valid h02 (Fin.ext e)
  have b1 := (c 0).isLt
  have b2 := (c 1).isLt
  have b3 := (c 2).isLt
  omega

theorem tri2_connected : tri2.Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨0, fun x => ?_⟩
  by_cases hx : x = 0
  · rw [hx]
  · exact Adj.reachable (by rw [tri2_adj]; exact ⟨Ne.symm hx, Or.inl rfl⟩)

theorem tri2_absent : ¬ (proc 4 tri2 1).Adj 3 4 := by
  rw [proc_succ, proc_zero]
  rintro (h | ⟨-, hp⟩)
  · rw [tri2_adj] at h
    revert h
    decide
  · obtain ⟨f, hf⟩ := hp.exists_isPathFn
    have h1 := hf.adj 0 (by omega)
    have h3 := hf.adj 2 (by omega)
    have hs := hf.stop
    rw [hf.start] at h1
    simp only [show 4 - 1 = 2 + 1 from rfl] at hs
    rw [hs] at h3
    rw [tri2_adj] at h1 h3
    have a1 : (f (0 + 1)).val = 0 := by
      rcases h1 with ⟨-, h | h | h⟩
      · exact absurd h (by decide)
      · exact h
      · exact absurd h.1 (by decide)
    have a2 : (f 2).val = 0 := by
      rcases h3 with ⟨-, h | h | h⟩
      · exact h
      · exact absurd h (by decide)
      · exact absurd h.2 (by decide)
    have := hf.inj 1 2 (by omega) (by omega) (Fin.ext (by rw [a2]; exact a1))
    omega

end Four

/-- **Lower bound** (K4.2(c)): for `n ≥ 5` some graph on `n` labelled vertices has
`τ_4(G) ≥ rE n 4 = ⌈log₃(2n - 4)⌉`. -/
theorem lower_four (n : ℕ) (hn : 5 ≤ n) : ∃ G : SimpleGraph (Fin n), rE n 4 ≤ runTime 4 G := by
  rw [rE_four]
  set r := Nat.clog 3 (2 * n - 4) with hr
  have hr2 : 2 ≤ r := (Nat.lt_clog_iff_pow_lt (by norm_num)).mpr (by norm_num; omega)
  have hlow : 3 ^ (r - 1) < 2 * n - 4 := by
    have := Nat.pow_pred_clog_lt_self (b := 3) (x := 2 * n - 4) (by norm_num) (by omega)
    rwa [Nat.pred_eq_sub_one] at this
  rcases (by omega : r = 2 ∨ 3 ≤ r) with h2 | h3
  · -- `n = 5, 6`: the triangle with two leaves
    refine ⟨Four.tri2.map (Fin.castLEEmb hn), ?_⟩
    rw [runTime_map, h2]
    have := Four.lt_runTime_of_absent Four.tri2 Four.tri2_connected Four.tri2_not_colorable
      (by decide : (3 : Fin 5) ≠ 4) Four.tri2_absent
    omega
  · -- `n ≥ 7`: the path with a triangle
    have hP9 : 9 ≤ 3 ^ (r - 1) := by
      calc 9 = 3 ^ 2 := by norm_num
        _ ≤ 3 ^ (r - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hPo : 3 ^ (r - 1) % 2 = 1 := by rw [Nat.pow_mod]; norm_num
    set ℓ := (3 ^ (r - 1) - 1) / 2 with hℓ
    have hℓn : ℓ + 3 ≤ n := by omega
    refine ⟨(PD ℓ).map (Fin.castLEEmb hℓn), ?_⟩
    rw [runTime_map]
    have hA := pd_absent (k := 4) (ℓ := ℓ) (r := r) (by norm_num) ⟨2, rfl⟩ (by omega) hr2
      (by norm_num; omega)
    have := Four.lt_runTime_of_absent (PD ℓ) (Four.pd_connected (by omega))
      (Four.pd_not_colorable (by omega)) (a := pdV ℓ) (b := pdW ℓ)
      (fun e => by have := congrArg Fin.val e; simp [pdV, pdW] at this) hA
    omega

end Cycbp
