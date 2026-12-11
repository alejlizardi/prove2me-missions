/-
# Hosts: close pairs, bounded hosts, bipartite and non-bipartite hosts, and the upper bound

Source: Perry unit CT-EVEN, `FINDINGS.md`, R3.4 (Proposition BIP, Theorem B'), R3.5 (Theorem S',
Corollary C), R3.6 (Theorem M', upper bound). Each result is stated with the process, paths, trees
and colourings only, and is proved from the ones before it:

* `close_pairs_even`   — close pairs in trees (R3.4, Proposition BIP, case `d ≤ k - 3`; R1.6);
* `bounded_host_even`  — R3.5, Corollary C, from the close pairs (`close_pairs_even`, Lemma K6),
  Lemma H and Theorem D (`bip_or_complete`);
* `bip_host_even`      — R3.4, Theorem B', in the form `τ ≤ max(k/2, r(m,k))`, from Corollary C;
* `short_oddWalk_even` — R3.5, Theorem S', round `k/2 + 1`, from Corollary C on an extracted host;
* `nonbip_host_even`   — the non-bipartite case of R3.6, Theorem M': Theorem S' for short odd
  walks, the long-walk lemmas of FMS I (`k ≥ 8`) or of `SixWalk.lean` (`k = 6`) for the others;
* `upper_even_all`     — R3.6, Theorem M', upper half: component by component, from the order-`k`
  theorem, Theorem B' and the non-bipartite case.

Status: 0 `sorry`, 0 `axiom`.
-/
import CycbpEven.Upper
import CycbpEven.Close
import CycbpEven.K6
import CycbpEven.SixWalk
import CycbpEven.OrderKEven

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

/-- **Close pairs in trees.** Let `k ≥ 6` be even and `T` a tree with at least `k + 1` vertices that
contains a `k`-path. If `x` and `y` are joined in `T` by a path with an odd number of edges, fewer
than `k - 1`, then `xy` is an edge of `T_κ`, `κ = max(⌊k/4⌋ + 2, ⌈⌊k/4⌋/2⌉ + 3)`. -/
theorem close_pairs_even [Fintype V] {k : ℕ} (hk : 6 ≤ k) (heven : Even k) {T : SimpleGraph V}
    (hT : T.IsTree) (hcard : k + 1 ≤ Fintype.card V) {R : ℕ → V} {a b : V}
    (hR : IsPathFn T k R a b) {x y : V} (p : T.Walk x y) (hp : p.IsPath) (hodd : Odd p.length)
    (hlen : p.length < k - 1) :
    (proc k T (max (k / 4 + 2) ((k / 4 + 1) / 2 + 3))).Adj x y :=
  closePairs_even hk heven V T hT hcard ⟨R, a, b, hR⟩ x y p hp hodd hlen

/-- The close pairs by any round `ρ ≥ κ_k` (`κ_6 = 3`, `κ_k = max(⌊k/4⌋ + 2, ⌈⌊k/4⌋/2⌉ + 3)` for
`k ≥ 8`), as a `ClosePairs` statement. -/
theorem closePairs_kappa {k : ℕ} (hk : 6 ≤ k) (heven : Even k) {ρ : ℕ} (hρ3 : 3 ≤ ρ)
    (hρ : 8 ≤ k → max (k / 4 + 2) ((k / 4 + 1) / 2 + 3) ≤ ρ) : ClosePairs.{u} k ρ := by
  intro W _ T hT hcard hR x y p hp hodd hlen
  rcases (by obtain ⟨m, hm⟩ := heven; omega : k = 6 ∨ 8 ≤ k) with rfl | h8
  · exact proc_mono 6 T hρ3 (closePairs_six W T hT hcard hR x y p hp hodd hlen)
  · obtain ⟨R, a, b, hR⟩ := hR
    exact proc_mono k T (hρ h8) (close_pairs_even hk heven hT hcard hR p hp hodd hlen)

/-- **Corollary C (hosts of bounded order).** Let `k ≥ 6` be even, `ρ ≥ κ_k`, and `H` connected
with a `k`-path and `k + 1 ≤ |V(H)| ≤ D_ρ + 1`, `D_ρ = (k-1)^{ρ-2} ((k-1)² + 4(k-1) - 3)/2`. Then
every pair of vertices with different colours in a proper 2-colouring of `H` is an edge of `H_ρ`,
and if `H` is not bipartite then `H_{ρ+1}` is complete. -/
theorem bounded_host_even [Fintype V] {k : ℕ} (hk : 6 ≤ k) (heven : Even k) {H : SimpleGraph V}
    (hconn : H.Connected) {R : ℕ → V} {a b : V} (hR : IsPathFn H k R a b) {ρ : ℕ} (hρ3 : 3 ≤ ρ)
    (hρ : 8 ≤ k → max (k / 4 + 2) ((k / 4 + 1) / 2 + 3) ≤ ρ)
    (hcard : k + 1 ≤ Fintype.card V)
    (hcard' : Fintype.card V ≤ (k - 1) ^ (ρ - 2) * (((k - 1) ^ 2 + 4 * (k - 1) - 3) / 2) + 1) :
    (∀ c : H.Coloring Bool, ∀ x y, c x ≠ c y → (proc k H ρ).Adj x y) ∧
      (¬ H.Colorable 2 → proc k H (ρ + 1) = ⊤) :=
  bip_or_complete hk heven hconn hR (by omega) hcard'
    (fun T _ hT hRT x y p hp hodd hlen =>
      closePairs_kappa hk heven hρ3 hρ V T hT hcard ⟨R, a, b, hRT⟩ x y p hp hodd hlen)

/-- `κ_k ≤ k/2`. -/
theorem kappa_le_half {k : ℕ} (h8 : 8 ≤ k) : max (k / 4 + 2) ((k / 4 + 1) / 2 + 3) ≤ k / 2 :=
  max_le (by omega) (by omega)

/-- **Theorem B' (bipartite hosts)**, in the form `τ ≤ max(k/2, r(m,k))`. Let `k ≥ 6` be even and
`G` a connected graph on `m ≥ k + 1` vertices with a `k`-path and a proper 2-colouring `c`. Then
every pair with different colours is an edge of `G_I` for every `I ≥ max(k/2, r(m,k))`. -/
theorem bip_host_even [Fintype V] {k : ℕ} (hk : 6 ≤ k) (heven : Even k) {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : k + 1 ≤ Fintype.card V) {R : ℕ → V} {a b : V}
    (hR : IsPathFn G k R a b) (c : G.Coloring Bool) {I : ℕ}
    (hI : max (k / 2) (rE (Fintype.card V) k) ≤ I) {x y : V} (hxy : c x ≠ c y) :
    (proc k G I).Adj x y := by
  have h1 : k / 2 ≤ I := le_trans (le_max_left _ _) hI
  have h2 : rE (Fintype.card V) k ≤ I := le_trans (le_max_right _ _) hI
  have hb : 1 < k - 1 := by omega
  have h5 : 5 * k ≤ k ^ 2 := by nlinarith
  have hclog : 2 * Fintype.card V + k ^ 2 - 5 * k ≤ (k - 1) ^ I :=
    le_trans (Nat.le_pow_clog hb _) (Nat.pow_le_pow_right (by omega) h2)
  have hD := pow_le_two_Dbd (k := k) (I := I) (by omega) (by omega)
  have hcard' : Fintype.card V ≤ Dbd k I + 1 := by omega
  exact (bounded_host_even hk heven hconn hR (ρ := I) (by omega)
    (fun h8 => le_trans (kappa_le_half h8) h1) hcard hcard').1 c x y hxy

/-- **Theorem S'**, general round. Let `k ≥ 6` be even, `G` connected of order `≥ k + 1` with a
`k`-path, `ρ ≥ κ_k`, and `x ≠ y` joined by a walk `w` with an odd number of edges such that
`max (k+1) (|w| + k + k/2 - 2) ≤ D_ρ + 1`. Then `xy` is an edge of `G_{ρ+1}`: the walk and a
`k`-path lie in a connected host of order at most `D_ρ + 1` (Lemma X), to which Corollary C
applies. -/
theorem adj_of_short_oddWalk_even [Fintype V] {k : ℕ} (hk : 6 ≤ k) (heven : Even k)
    {G : SimpleGraph V} (hconn : G.Connected) (hcard : k + 1 ≤ Fintype.card V) {R : ℕ → V}
    {a b : V} (hR : IsPathFn G k R a b) {ρ : ℕ} (hρ3 : 3 ≤ ρ)
    (hρ : 8 ≤ k → max (k / 4 + 2) ((k / 4 + 1) / 2 + 3) ≤ ρ)
    {x y : V} (hxy : x ≠ y) (w : G.Walk x y) (hw : Odd w.length)
    (hN : max (k + 1) (w.length + k + k / 2 - 2) ≤ Dbd k ρ + 1) :
    (proc k G (ρ + 1)).Adj x y := by
  classical
  obtain ⟨q, hq, hql⟩ := hR.hasKPath
  obtain ⟨S, hwS, hconnS, ⟨R1, a1, b1, hR1, hR1S⟩, hSk, hSle⟩ :=
    exists_host hconn (by omega) (Nat.even_iff.mp heven) hcard q hq hql w
  obtain ⟨R', a', b', hR'⟩ := ind_pathFn hR1 hR1S
  have hcardW : Fintype.card {v // v ∈ S} = S.card := Fintype.card_coe S
  have hcardD : Fintype.card {v // v ∈ S} ≤ Dbd k ρ + 1 := by rw [hcardW]; omega
  have hmain := bounded_host_even hk heven hconnS hR' hρ3 hρ (by rw [hcardW]; exact hSk) hcardD
  have hxS := hwS x w.start_mem_support
  have hyS := hwS y w.end_mem_support
  suffices h : (proc k (ind G S) (ρ + 1)).Adj ⟨x, hxS⟩ ⟨y, hyS⟩ from
    ind_back G S k (ρ + 1) _ _ h
  by_cases hcol : (ind G S).Colorable 2
  · obtain ⟨c2⟩ := hcol
    let cH : (ind G S).Coloring Bool := (ind G S).recolorOfEquiv finTwoEquiv c2
    obtain ⟨w', hw'⟩ := ind_walk G S w hwS hxS hyS
    have hne : cH ⟨x, hxS⟩ ≠ cH ⟨y, hyS⟩ :=
      (odd_length_iff_ne cH w').mp (by rw [hw']; exact hw)
    exact proc_mono _ _ (Nat.le_succ ρ) (hmain.1 cH _ _ hne)
  · rw [hmain.2 hcol, top_adj]
    exact fun e => hxy (congrArg Subtype.val e)

/-- **Theorem S' (short odd walks).** Let `k ≥ 6` be even, `G` connected on at least `k + 1`
vertices with a `k`-path, and `x ≠ y` joined by a walk with an odd number of edges, fewer than
`4(k-1)²`. Then `xy` is an edge of `G_{k/2+1}`. -/
theorem short_oddWalk_even [Fintype V] {k : ℕ} (hk : 6 ≤ k) (heven : Even k) {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : k + 1 ≤ Fintype.card V) {R : ℕ → V} {a b : V}
    (hR : IsPathFn G k R a b) {x y : V} (hxy : x ≠ y) (w : G.Walk x y) (hw : Odd w.length)
    (hlen : w.length < 4 * (k - 1) ^ 2) : (proc k G (k / 2 + 1)).Adj x y := by
  rcases (by obtain ⟨m, hm⟩ := heven; omega : k = 6 ∨ 8 ≤ k) with rfl | h8
  · have hD : Dbd 6 3 = 105 := by unfold Dbd; norm_num
    have ho := Nat.odd_iff.mp hw
    norm_num at hlen
    exact adj_of_short_oddWalk_even (k := 6) (by norm_num) heven hconn hcard hR (ρ := 3)
      le_rfl (fun h => absurd h (by norm_num)) hxy w hw
      (by rw [hD]; exact max_le (by norm_num) (by omega))
  · have h4 : 4 ≤ max (k / 4 + 2) ((k / 4 + 1) / 2 + 3) :=
      le_trans (by omega : 4 ≤ k / 4 + 2) (le_max_left _ _)
    have hN := Dbd_four_le h8 h4
    have h := adj_of_short_oddWalk_even hk heven hconn hcard hR
      (ρ := max (k / 4 + 2) ((k / 4 + 1) / 2 + 3)) (by omega) (fun _ => le_rfl) hxy w hw
      (max_le (by omega) (by omega))
    exact proc_mono k G (by have := kappa_le_half h8; omega) h

/-- Non-bipartite hosts for `k ≥ 8`: Theorem S' for short odd walks, the FMS I lemmas for long
ones. -/
theorem adj_nonbip_even [Fintype V] {k : ℕ} (hk : 8 ≤ k) (heven : Even k) {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : k + 1 ≤ Fintype.card V) {R : ℕ → V} {a b : V}
    (hR : IsPathFn G k R a b) (hnb : ¬ G.Colorable 2) {n : ℕ}
    (hn : Fintype.card V ≤ n) {I : ℕ} (hIk : k / 2 + 1 ≤ I)
    (hIr : rE n k ≤ I) {x y : V} (hxy : x ≠ y) : (proc k G I).Adj x y := by
  have hk4 : 4 ≤ k := by omega
  have hb : 1 < k - 1 := by omega
  have hn2 : 2 ≤ n := by omega
  obtain ⟨u, L, c, hf, hodd, hcL, hL, hends⟩ := exists_foldWalk hconn hnb hxy
  have hne : u 0 ≠ u L := by
    rcases hends with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [h0, h1]; exact hxy
    · rw [h0, h1]; exact hxy.symm
  suffices hmain : (proc k G I).Adj (u 0) (u L) by
    rcases hends with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [h0, h1] at hmain; exact hmain
    · rw [h0, h1] at hmain; exact hmain.symm
  have hb2 : 9 ≤ (k - 1) ^ 2 := by
    have : 3 ^ 2 ≤ (k - 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  by_cases hshort : L < 4 * (k - 1) ^ 2
  · obtain ⟨w, hw⟩ := hf.walk.exists_walk
    exact proc_mono k G hIk (short_oddWalk_even (by omega) heven hconn hcard hR hne w
      (by rw [hw]; exact hodd) (by rw [hw]; exact hshort))
  push Not at hshort
  by_cases hmid : L + k ^ 3 ≤ (k - 1) ^ I
  · exact hf.midwalk hk4 heven hodd hcL hL hne hshort (by omega) hmid
  push Not at hmid
  have hclog : 2 * n + k ^ 2 - 5 * k ≤ (k - 1) ^ I :=
    le_trans (Nat.le_pow_clog hb _) (Nat.pow_le_pow_right (by omega) hIr)
  have hclogZ : 2 * (n : ℤ) + (k : ℤ) ^ 2 - 5 * (k : ℤ) ≤ ((k : ℤ) - 1) ^ I := by
    rw [← rE_arg_cast hk4 hn2]
    have : (((k - 1) ^ I : ℕ) : ℤ) = ((k : ℤ) - 1) ^ I := by
      push_cast [show 1 ≤ k by omega]; ring
    rw [← this]
    exact_mod_cast hclog
  obtain ⟨hc1, hc2⟩ := hf.card_arms hcL hL (by omega) hne
  have hcn : (c : ℤ) + 2 ≤ n := by exact_mod_cast (le_trans hc1 hn)
  have hcn' : (L : ℤ) - c + 2 ≤ n := by
    have : L - c + 2 ≤ n := le_trans hc2 hn
    have h' : ((L - c + 2 : ℕ) : ℤ) ≤ n := by exact_mod_cast this
    push_cast [show c ≤ L by omega] at h'
    exact h'
  exact hf.longwalk hk4 heven hodd hcL hL hne (two_cube_le_pow hk (by omega)) hmid
    (by linarith) (by linarith)

/-- Non-bipartite hosts at `k = 6`: Theorem S' (with Lemma K6) for short odd walks, the sharp
forms of FMS I Claims 6.9 and 6.11 for long ones. -/
theorem adj_nonbip_six [Fintype V] {G : SimpleGraph V} (hconn : G.Connected)
    (hcard : 7 ≤ Fintype.card V) {R : ℕ → V} {a b : V} (hR : IsPathFn G 6 R a b)
    (hnb : ¬ G.Colorable 2) {n : ℕ} (hn : Fintype.card V ≤ n) {I : ℕ} (hI4 : 4 ≤ I)
    (hIr : rE n 6 ≤ I) {x y : V} (hxy : x ≠ y) : (proc 6 G I).Adj x y := by
  obtain ⟨u, L, c, hf, hodd, hcL, hL, hends⟩ := exists_foldWalk hconn hnb hxy
  have hne : u 0 ≠ u L := by
    rcases hends with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [h0, h1]; exact hxy
    · rw [h0, h1]; exact hxy.symm
  suffices hmain : (proc 6 G I).Adj (u 0) (u L) by
    rcases hends with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [h0, h1] at hmain; exact hmain
    · rw [h0, h1] at hmain; exact hmain.symm
  by_cases hshort : L < 100
  · obtain ⟨w, hw⟩ := hf.walk.exists_walk
    exact proc_mono 6 G hI4 (short_oddWalk_even (k := 6) (by norm_num) ⟨3, rfl⟩ hconn hcard hR
      hne w (by rw [hw]; exact hodd) (by rw [hw]; exact lt_of_lt_of_le hshort (by norm_num)))
  push Not at hshort
  by_cases hmid : L + 59 < 5 ^ I
  · have hmidZ : (L : ℤ) + 59 < (5 : ℤ) ^ I := by exact_mod_cast hmid
    exact hf.midwalk' (k := 6) (by norm_num) ⟨3, rfl⟩ hodd hcL hL hne (le_trans (by norm_num) hshort)
      (by omega) (by push_cast; norm_num; linarith)
  push Not at hmid
  have hclog : 2 * n + 6 ^ 2 - 5 * 6 ≤ (6 - 1) ^ I :=
    le_trans (Nat.le_pow_clog (by norm_num) _) (Nat.pow_le_pow_right (by norm_num) hIr)
  norm_num at hclog
  obtain ⟨hc1, hc2⟩ := hf.card_arms hcL hL (by omega) hne
  exact hf.longwalk_six hodd hcL hL hne hI4 hmid (by omega) (by omega)

/-- **Non-bipartite hosts** (the non-bipartite case of Theorem M'). Let `k ≥ 6` be even and `G` a
connected graph that is not bipartite, has at least `k + 1` and at most `n` vertices and contains a
`k`-path. Then `G_I` is complete for every `I ≥ max(k/2 + 1, r(n,k))`. -/
theorem nonbip_host_even [Fintype V] {k : ℕ} (hk : 6 ≤ k) (heven : Even k) {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : k + 1 ≤ Fintype.card V) {R : ℕ → V} {a b : V}
    (hR : IsPathFn G k R a b) (hnb : ¬ G.Colorable 2) {n : ℕ} (hn : Fintype.card V ≤ n) {I : ℕ}
    (hI : max (k / 2 + 1) (rE n k) ≤ I) : proc k G I = ⊤ := by
  have h1 : k / 2 + 1 ≤ I := le_trans (le_max_left _ _) hI
  have h2 : rE n k ≤ I := le_trans (le_max_right _ _) hI
  ext x y
  simp only [top_adj]
  refine ⟨fun h => (proc k G I).ne_of_adj h, fun hxy => ?_⟩
  rcases (by obtain ⟨m, hm⟩ := heven; omega : k = 6 ∨ 8 ≤ k) with rfl | h8
  · exact adj_nonbip_six hconn hcard hR hnb hn (by omega) h2 hxy
  · exact adj_nonbip_even h8 heven hconn hcard hR hnb hn h1 h2 hxy

/-- **Upper half** (Theorem M', upper bound), every even `k ≥ 6`: every graph on `n` vertices has
running time at most `max(k/2 + 1, r(n,k))`. A pair joined in round `I + 1` lies in one component;
a component on at most `k` vertices has stopped (order-`k` theorem), a bipartite one has all its
cross pairs (Theorem B'), and any other one is complete. -/
theorem upper_even_all {k : ℕ} (hk : 6 ≤ k) (heven : Even k) {n : ℕ} (G : SimpleGraph (Fin n)) :
    runTime k G ≤ max (k / 2 + 1) (rE n k) := by
  classical
  obtain ⟨I, hIdef⟩ : ∃ I, I = max (k / 2 + 1) (rE n k) := ⟨_, rfl⟩
  have hI1 : k / 2 + 1 ≤ I := hIdef ▸ le_max_left _ _
  have hI2 : rE n k ≤ I := hIdef ▸ le_max_right _ _
  rw [← hIdef]
  apply runTime_le
  apply le_antisymm (proc_mono k G (Nat.le_succ I))
  intro x y h
  have hR1 := h
  rw [proc_succ] at h
  rcases h with h | ⟨hxy, hp⟩
  · exact h
  obtain ⟨f, hf⟩ := hp.exists_isPathFn
  set S := Finset.univ.filter (G.Reachable x) with hSdef
  have hreachf := pathFn_reach (reach_proc (k := k) G I) hf
  have hfS : ∀ t, t < k → f t ∈ S := fun t ht => by
    rw [hSdef, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hreachf t ht⟩
  have hSk : k ≤ S.card := by
    rw [← pset_card hf]
    exact Finset.card_le_card (fun z hz => by obtain ⟨t, ht, rfl⟩ := mem_pset.mp hz; exact hfS t ht)
  have hxS : x ∈ S := by rw [← hf.start]; exact hfS 0 hf.pos
  have hyS : y ∈ S := by rw [← hf.stop]; exact hfS _ (by have := hf.pos; omega)
  have hSclosed : ∀ a b, a ∈ S → G.Reachable a b → b ∈ S := fun a b ha hab => by
    rw [hSdef, Finset.mem_filter] at ha ⊢; exact ⟨Finset.mem_univ _, ha.2.trans hab⟩
  let e := Function.Embedding.subtype (fun z => z ∈ S)
  set H := G.comap e with hHdef
  have back : ∀ i (a b : {z // z ∈ S}), (proc k H i).Adj a b → (proc k G i).Adj a b := by
    intro i a b hab
    have hle := proc_le_proc (k := k) (map_comap_le e G) i
    rw [proc_map] at hle
    exact hle ((SimpleGraph.map_adj e _ _ _).mpr ⟨a, b, hab, rfl, rfl⟩)
  have h1 : (proc k H (I + 1)).Adj ⟨x, hxS⟩ ⟨y, hyS⟩ :=
    comp_lift G (fun z => z ∈ S) hSclosed (I + 1) ⟨x, hxS⟩ ⟨y, hyS⟩ hR1
  suffices hH : (proc k H I).Adj ⟨x, hxS⟩ ⟨y, hyS⟩ from back I _ _ hH
  by_contra hno
  have hne : proc k H I ≠ proc k H (I + 1) := fun heq => hno (by rw [heq]; exact h1)
  have hlt : I < runTime k H := lt_runTime hne
  have hcard : Fintype.card {z // z ∈ S} = S.card := Fintype.card_coe S
  have hcardn : Fintype.card {z // z ∈ S} ≤ n := by
    rw [hcard]
    have := Finset.card_le_univ S
    simpa using this
  rcases (by omega : S.card ≤ k ∨ k + 1 ≤ S.card) with hS | hS
  · have := runTime_le_of_card_le hk (Nat.even_iff.mp heven) H (by rw [hcard]; exact hS)
    omega
  · have hS' : k + 1 ≤ Fintype.card {z // z ∈ S} := by rw [hcard]; exact hS
    have lift : ∀ (a b : Fin n) (w : G.Walk a b) (ha : a ∈ S) (hb : b ∈ S),
        H.Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b w
      induction w with
      | nil => intro ha hb; exact Reachable.refl _
      | cons hadj w ih =>
        intro ha hb
        have hc := hSclosed _ _ ha hadj.reachable
        exact (Adj.reachable (show H.Adj ⟨_, ha⟩ ⟨_, hc⟩ from hadj)).trans (ih hc hb)
    have hconn : H.Connected := by
      have : Nonempty {z // z ∈ S} := ⟨⟨x, hxS⟩⟩
      refine ⟨fun u v => ?_⟩
      have hu : G.Reachable x u.1 := (Finset.mem_filter.mp u.2).2
      have hv : G.Reachable x v.1 := (Finset.mem_filter.mp v.2).2
      obtain ⟨wu⟩ := hu
      obtain ⟨wv⟩ := hv
      exact (lift _ _ wu hxS u.2).symm.trans (lift _ _ wv hxS v.2)
    have hpos : 0 < runTime k H := by omega
    obtain ⟨R, a, b, hR⟩ := exists_pathFn_of_runTime_pos hpos
    by_cases hcol : H.Colorable 2
    · obtain ⟨c2⟩ := hcol
      let c : H.Coloring Bool := H.recolorOfEquiv finTwoEquiv c2
      have hc := proc_coloring heven c (I + 1) _ _ h1
      have hmono : rE (Fintype.card {z // z ∈ S}) k ≤ rE n k :=
        Nat.clog_mono_right (k - 1) (by omega)
      exact hno (bip_host_even hk heven hconn hS' hR c (max_le (by omega) (by omega)) hc)
    · have htop := nonbip_host_even hk heven hconn hS' hR hcol hcardn (max_le hI1 hI2)
      exact hno (by
        rw [htop, top_adj]
        exact fun heq => hxy (congrArg Subtype.val heq))

end Cycbp
