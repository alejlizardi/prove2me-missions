/-
# `k = 4`: the upper bounds (Theorem K4.2 (a), (b) and the upper half of (c))

Source: CT-EVEN, `FINDINGS.md`, R1.12 Addendum (k = 4), Theorem K4.2.

* `bip_host_four` (K4.2(a), upper bound): a 2-colourable graph on `m` vertices has
  `τ ≤ ⌈log₃(m - 2)⌉` (Lemma P4 on a shortest path; the process keeps the colouring).
* `runTime_four_le_card`: every graph on `m` vertices has `τ ≤ ⌈log₃(2m - 4)⌉`: the process only
  joins pairs joined by an odd walk, and those are joined by that round (`adj_of_oddWalk_four`).
* `nonbip_four_top`, `nonbip_host_four` (K4.2(b)): a connected non-bipartite graph on `m`
  vertices is complete after `⌈log₃(2m - 4)⌉` rounds.
* `runTime_le_one_of_card_four` (K4.2(b), `m = 4`): every graph on 4 vertices has `τ ≤ 1`.
* `upper_four` (K4.2(c), upper half): every graph on `Fin n` has `τ ≤ rE n 4`.

Deviations from the source: none of the bounds needs a lower bound on the order (`m ≥ 4`,
`m ≥ 5`, `n ≥ 5`), and the bipartite bound does not need connectivity. The source assembles (c)
component by component (Comp); here no components are needed, since a pair joined by the process
is joined in `G` by an odd walk, whose shortest version lives in `G` itself (`L ≤ 2|V| - 5`).

Status: 0 `sorry`, 0 `axiom`.
-/
import CycbpEven.Four.OddWalk
import FMS1.Support.Even.Upper.BipPres
import FMS1.Support.Even.Upper.NonBip.OddWalk
import CycbpEven.Sides
import CycbpEven.Extract
import FMS1.Support.Even.RE

namespace Cycbp

open SimpleGraph

universe u

/-- **K4.2(a), upper bound (bipartite graphs).** Every 2-colourable graph on `m` vertices has
`τ_4(G) ≤ ⌈log₃(m - 2)⌉`. -/
theorem bip_host_four {V : Type u} [Fintype V] (G : SimpleGraph V) (hcol : G.Colorable 2) :
    runTime 4 G ≤ Nat.clog 3 (Fintype.card V - 2) := by
  classical
  obtain ⟨c2⟩ := hcol
  let c : G.Coloring Bool := G.recolorOfEquiv finTwoEquiv c2
  set j := Nat.clog 3 (Fintype.card V - 2) with hj
  have hpow : Fintype.card V - 2 ≤ 3 ^ j := Nat.le_pow_clog (by norm_num) _
  have hodd3 : 3 ^ j % 2 = 1 := by rw [Nat.pow_mod]; norm_num
  apply runTime_le
  refine le_antisymm (proc_mono 4 G (Nat.le_succ j)) (fun x y h => ?_)
  have hc := proc_coloring ⟨2, rfl⟩ c (j + 1) x y h
  obtain ⟨w, -⟩ := exists_odd_walk_of_proc_adj ⟨2, rfl⟩ G (j + 1) x y h
  let p := w.bypass
  have hp : p.IsPath := w.bypass_isPath
  have hpodd : Odd p.length := (odd_length_iff_ne c p).mpr hc
  have hlt : p.length < Fintype.card V := hp.length_lt
  have hu := isPathFn_getVert p hp (k := p.length + 1) (by omega) le_rfl
  rw [Nat.add_sub_cancel, Walk.getVert_length] at hu
  obtain ⟨d, hd⟩ := hpodd
  exact adj_of_odd_path_four hu (by omega) (by omega)

/-- Every graph on `m` vertices has `τ_4(G) ≤ ⌈log₃(2m - 4)⌉`. -/
theorem runTime_four_le_card {V : Type u} [Fintype V] (G : SimpleGraph V) :
    runTime 4 G ≤ Nat.clog 3 (2 * Fintype.card V - 4) := by
  set I := Nat.clog 3 (2 * Fintype.card V - 4) with hI
  apply runTime_le
  refine le_antisymm (proc_mono 4 G (Nat.le_succ I)) (fun x y h => ?_)
  obtain ⟨w, hw⟩ := exists_odd_walk_of_proc_adj ⟨2, rfl⟩ G (I + 1) x y h
  exact adj_of_oddWalk_four G x y ((proc 4 G (I + 1)).ne_of_adj h) w hw I
    (Nat.le_pow_clog (by norm_num) _)

/-- **K4.2(b) (non-bipartite hosts).** A connected graph on `m` vertices that is not 2-colourable
is complete after `⌈log₃(2m - 4)⌉` rounds of the `C_4`-process. -/
theorem nonbip_four_top {V : Type u} [Fintype V] (G : SimpleGraph V) (hconn : G.Connected)
    (hnb : ¬ G.Colorable 2) : proc 4 G (Nat.clog 3 (2 * Fintype.card V - 4)) = ⊤ := by
  ext x y
  rw [top_adj]
  refine ⟨fun h => (proc 4 G _).ne_of_adj h, fun hxy => ?_⟩
  obtain ⟨L, u, hodd, hwalk, h0, hL⟩ := exists_odd_walkFn hconn hnb x y
  obtain ⟨w, hw⟩ := hwalk.exists_walk
  subst h0 hL
  exact adj_of_oddWalk_four G _ _ hxy w (by rw [hw]; exact hodd) _
    (Nat.le_pow_clog (by norm_num) _)

/-- **K4.2(b), running-time form.** A connected graph on `m` vertices that is not 2-colourable has
`τ_4(G) ≤ ⌈log₃(2m - 4)⌉`. -/
theorem nonbip_host_four {V : Type u} [Fintype V] (G : SimpleGraph V) (hconn : G.Connected)
    (hnb : ¬ G.Colorable 2) : runTime 4 G ≤ Nat.clog 3 (2 * Fintype.card V - 4) :=
  runTime_le_of_top (nonbip_four_top G hconn hnb)

/-- **K4.2(b), `m = 4`.** Every graph on 4 vertices has `τ_4(G) ≤ 1`. -/
theorem runTime_le_one_of_card_four {V : Type u} [Fintype V] (G : SimpleGraph V)
    (hcard : Fintype.card V = 4) : runTime 4 G ≤ 1 := by
  apply runTime_le
  refine le_antisymm (proc_mono 4 G (Nat.le_succ 1)) (fun x y h => ?_)
  have hxy := (proc 4 G 2).ne_of_adj h
  obtain ⟨w, hw⟩ := exists_odd_walk_of_proc_adj ⟨2, rfl⟩ G 2 x y h
  obtain ⟨u, L, c, hf, hcL, ⟨m, hm⟩, hL, rfl, rfl⟩ := exists_foldWalk_of_odd_walk G _ _ hxy w hw
  have hL13 : L = 1 ∨ L = 3 := by omega
  rcases hL13 with rfl | rfl
  · exact le_proc 4 G 1 (hf.walk 0 (by omega))
  · -- `L = 3`: the four positions carry four distinct vertices, a path on 4 vertices
    have h01 := hf.walk 0 (by omega)
    have h12 := hf.walk 1 (by omega)
    have h23 := hf.walk 2 (by omega)
    refine adj_succ_of_four (i := 0) h01 h12 h23 (fun e => ?_) (fun e => ?_) hxy
    · have := hf.sym 0 2 (by omega) (by omega) e
      omega
    · have := hf.sym 1 3 (by omega) (by omega) e
      omega

theorem rE_four (n : ℕ) : rE n 4 = Nat.clog 3 (2 * n - 4) := by
  unfold rE
  norm_num
  rw [show 2 * n + 16 - 20 = 2 * n - 4 by omega]

/-- **Upper bound** (K4.2(c)): every graph on `n` labelled vertices has `τ_4(G) ≤ rE n 4`,
i.e. `⌈log₃(2n - 4)⌉`. -/
theorem upper_four (n : ℕ) (G : SimpleGraph (Fin n)) : runTime 4 G ≤ rE n 4 := by
  rw [rE_four]
  have h := runTime_four_le_card G
  rwa [Fintype.card_fin] at h

end Cycbp
