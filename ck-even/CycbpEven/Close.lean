/-
# Close pairs in trees

Source: CT-EVEN, FINDINGS R1.6 (Lemma E8 and the first case of Theorem E10), with a simpler
extraction: instead of a small subtree, a `k`-path is chosen such that both vertices are within
distance `k - 1` of it (`exists_near`); this is all that the landing move needs.

`closePairs_even`: for even `k ≥ 6`, `ClosePairs k (max (⌊k/4⌋ + 2) (⌈⌊k/4⌋/2⌉ + 3))`, i.e. in a tree
of order `≥ k + 1` with a `k`-path, two vertices joined by a tree path with an odd number `< k - 1`
of edges are adjacent after `T_k + 1` rounds (4, 4, 4, 5, 5, 6 for `k = 6, …, 16`).

Status: 0 `sorry`, 0 `axiom`.
-/
import CycbpEven.E7
import CycbpEven.Extract

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

/-- A walk from `z` to the set `P` of least length; it is a path and meets `P` only at its end. -/
theorem exists_shortest_to {G : SimpleGraph V} (hconn : G.Connected) (P : V → Prop) {v0 : V}
    (hv0 : P v0) (z : V) :
    ∃ (v : V) (Z : G.Walk z v), Z.IsPath ∧ P v ∧ (∀ u ∈ Z.support, P u → u = v) ∧
      ∀ (v' : V) (Z' : G.Walk z v'), P v' → Z.length ≤ Z'.length := by
  classical
  have hex : ∃ n, ∃ (v : V) (Z : G.Walk z v), P v ∧ Z.length = n := by
    obtain ⟨Z, -⟩ := hconn.exists_isPath z v0
    exact ⟨Z.length, v0, Z, hv0, rfl⟩
  obtain ⟨v, Z0, hv, hZ0⟩ := Nat.find_spec hex
  have hmin : ∀ (v' : V) (Z' : G.Walk z v'), P v' → Nat.find hex ≤ Z'.length :=
    fun v' Z' hv' => Nat.find_min' hex ⟨v', Z', hv', rfl⟩
  have hb : Z0.bypass.length ≤ Nat.find hex := le_of_le_of_eq Z0.length_bypass_le_length hZ0
  refine ⟨v, Z0.bypass, Z0.bypass_isPath, hv, fun u hu hPu => ?_,
    fun v' Z' hv' => le_trans hb (hmin v' Z' hv')⟩
  by_contra hne
  have h1 := Walk.length_takeUntil_lt_length hu hne
  have h2 := hmin u (Z0.bypass.takeUntil u hu) hPu
  omega

/-- `z` has a path of length at most `k - 1` to the `k`-path `Wf` that meets it only at its end. -/
def NearPath (T : SimpleGraph V) (k : ℕ) (Wf : ℕ → V) (z : V) : Prop :=
  ∃ (v : V) (Z : T.Walk z v), Z.IsPath ∧ (∃ i, i < k ∧ Wf i = v) ∧
    (∀ u ∈ Z.support, (∃ i, i < k ∧ Wf i = u) → u = v) ∧ Z.length ≤ k - 1

/-- In a connected graph with a `k`-path, two vertices joined by a walk of length at most `k - 1`
are both near some `k`-path. -/
theorem exists_near {T : SimpleGraph V} (hconn : T.Connected) {k : ℕ} (hk : 2 ≤ k) {Q : ℕ → V}
    {a b : V} (hQ : IsPathFn T k Q a b) {x y : V} (p : T.Walk x y) (hp : p.length ≤ k - 1) :
    ∃ (Wf : ℕ → V) (a' b' : V), IsPathFn T k Wf a' b' ∧ NearPath T k Wf x ∧ NearPath T k Wf y := by
  obtain ⟨vx, Zx, hZx, hvx, honx, -⟩ :=
    exists_shortest_to hconn (fun v => ∃ i, i < k ∧ Q i = v) ⟨0, by omega, rfl⟩ x
  obtain ⟨vy, Zy, hZy, hvy, hony, -⟩ :=
    exists_shortest_to hconn (fun v => ∃ i, i < k ∧ Q i = v) ⟨0, by omega, rfl⟩ y
  by_cases hx : k ≤ Zx.length
  · have hW := isPathFn_getVert Zx hZx (k := k) (by omega) (by omega)
    refine ⟨Zx.getVert, x, _, hW, ?_, ?_⟩
    · exact ⟨x, Walk.nil, Walk.IsPath.nil, ⟨0, by omega, Zx.getVert_zero⟩,
        fun u hu _ => by simpa using hu, Nat.zero_le _⟩
    · obtain ⟨v, Z, hZ, hv, hon, hmin⟩ := exists_shortest_to hconn
        (fun v => ∃ i, i < k ∧ Zx.getVert i = v) ⟨0, by omega, rfl⟩ y
      refine ⟨v, Z, hZ, hv, hon, ?_⟩
      have := hmin x p.reverse ⟨0, by omega, Zx.getVert_zero⟩
      rw [Walk.length_reverse] at this
      omega
  by_cases hy : k ≤ Zy.length
  · have hW := isPathFn_getVert Zy hZy (k := k) (by omega) (by omega)
    refine ⟨Zy.getVert, y, _, hW, ?_, ?_⟩
    · obtain ⟨v, Z, hZ, hv, hon, hmin⟩ := exists_shortest_to hconn
        (fun v => ∃ i, i < k ∧ Zy.getVert i = v) ⟨0, by omega, rfl⟩ x
      refine ⟨v, Z, hZ, hv, hon, ?_⟩
      have := hmin y p ⟨0, by omega, Zy.getVert_zero⟩
      omega
    · exact ⟨y, Walk.nil, Walk.IsPath.nil, ⟨0, by omega, Zy.getVert_zero⟩,
        fun u hu _ => by simpa using hu, Nat.zero_le _⟩
  · exact ⟨Q, a, b, hQ, ⟨vx, Zx, hZx, hvx, honx, by omega⟩, ⟨vy, Zy, hZy, hvy, hony, by omega⟩⟩

/-- After one round a `k`-path closes to a `k`-cycle. -/
theorem isCyc_of_pathFn {T : SimpleGraph V} {k : ℕ} (hk : 2 ≤ k) {Wf : ℕ → V} {a b : V}
    (hW : IsPathFn T k Wf a b) : IsCyc (proc k T 1) k (fun i => Wf (i % k)) := by
  have hclose : (proc k T 1).Adj (Wf (k - 1)) (Wf 0) := by
    have h1 : proc k T 1 = step k T := proc_succ k T 0
    rw [h1]
    refine Or.inr ⟨fun e => ?_, (IsPathFn.hasKPath ⟨hW.pos, rfl, rfl, hW.adj, hW.inj⟩).symm⟩
    have := hW.inj _ _ (by omega) (by omega) e
    omega
  refine ⟨fun i => ?_, fun i => ?_, fun i j hij hjk e => ?_⟩
  · show (proc k T 1).Adj (Wf (i % k)) (Wf ((i + 1) % k))
    have hlt : i % k < k := Nat.mod_lt _ (by omega)
    have h1 : (i + 1) % k = (i % k + 1) % k := by
      rw [Nat.add_mod i 1 k, Nat.mod_eq_of_lt (show 1 < k by omega)]
    by_cases hr : i % k + 1 < k
    · rw [h1, Nat.mod_eq_of_lt hr]
      exact le_proc k T 1 (hW.adj _ hr)
    · have e1 : i % k + 1 = k := by omega
      rw [h1, e1, Nat.mod_self, show i % k = k - 1 by omega]
      exact hclose
  · show Wf ((i + k) % k) = Wf (i % k)
    rw [Nat.add_mod_right]
  · have e' : Wf (i % k) = Wf (j % k) := e
    have e1 : i % k = j % k :=
      hW.inj _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) e'
    have e2 : (j - i) % k = 0 := Nat.sub_mod_eq_zero_of_mod_eq e1.symm
    have e3 : (j - i) % k = j - i := Nat.mod_eq_of_lt (by omega)
    omega

/-- Landing along a shortest path to the cycle. -/
theorem adj_two_of_near {T : SimpleGraph V} {k : ℕ} {cyc : ℕ → V}
    (hc : IsCyc (proc k T 1) k cyc) {z v : V} (Z : T.Walk z v) (hZ : Z.IsPath) {s : ℕ}
    (hv : v = cyc s) (honly : ∀ u ∈ Z.support, (∃ i, u = cyc i) → u = v) (hl1 : 1 ≤ Z.length)
    (hlk : Z.length + 1 ≤ k) : (∀ i, z ≠ cyc i) ∧ ∃ A, (proc k T 2).Adj z (cyc A) := by
  have hinj := hZ.getVert_injOn
  have hend : ∀ n, n ≤ Z.length → Z.getVert n = v → n = Z.length := fun n hn e =>
    hinj (show n ≤ Z.length from hn) (show Z.length ≤ Z.length from le_refl _)
      (by rw [e, Z.getVert_length])
  have hoff : ∀ i, z ≠ cyc i := fun i e => by
    have h1 := honly z Z.start_mem_support ⟨i, e⟩
    have h2 := hend 0 (Nat.zero_le _) (by rw [Z.getVert_zero]; exact h1)
    omega
  refine ⟨hoff, s + (k - 1 - Z.length), ?_⟩
  have hp := hc.path_land (A := fun i => Z.getVert (Z.length - i)) (s := s) (l := Z.length) hl1
    hlk
    (by show Z.getVert (Z.length - 0) = cyc s; rw [Nat.sub_zero, Z.getVert_length]; exact hv)
    (fun i hi hil m e => by
      have h1 := honly _ (Z.getVert_mem_support (Z.length - i)) ⟨m, e⟩
      have h2 := hend _ (Nat.sub_le _ _) h1
      omega)
    (fun i hi => by
      have h1 := Z.adj_getVert_succ (i := Z.length - (i + 1)) (by omega)
      rw [show Z.length - (i + 1) + 1 = Z.length - i by omega] at h1
      exact le_proc k T 1 h1.symm)
    (fun i j hi hj e => by
      have h1 := hinj (show Z.length - i ≤ Z.length from Nat.sub_le _ _)
        (show Z.length - j ≤ Z.length from Nat.sub_le _ _) e
      omega)
  have hp' : HasKPath (proc k T 1) k z (cyc (s + (k - 1 - Z.length))) := by
    have e0 : Z.getVert (Z.length - Z.length) = z := by rw [Nat.sub_self, Z.getVert_zero]
    rw [e0] at hp
    exact hp
  exact adj_succ_of_hasKPath hp' (hoff _)

theorem near_cases {T : SimpleGraph V} {k : ℕ} (hk : 2 ≤ k) {Wf : ℕ → V}
    (hc : IsCyc (proc k T 1) k (fun i => Wf (i % k))) {z : V} (hz : NearPath T k Wf z) :
    (∃ i, z = (fun i => Wf (i % k)) i) ∨
      ((∀ i, z ≠ (fun i => Wf (i % k)) i) ∧ ∃ A, (proc k T 2).Adj z ((fun i => Wf (i % k)) A)) := by
  obtain ⟨v, Z, hZ, ⟨i0, hi0, hv⟩, honly, hlen⟩ := hz
  have hv' : v = (fun i => Wf (i % k)) i0 := by
    show v = Wf (i0 % k)
    rw [Nat.mod_eq_of_lt hi0]
    exact hv.symm
  by_cases h0 : Z.length = 0
  · exact Or.inl ⟨i0, (Walk.eq_of_length_eq_zero h0).trans hv'⟩
  · exact Or.inr (adj_two_of_near hc Z hZ hv'
      (fun u hu ⟨i, hi⟩ => honly u hu ⟨i % k, Nat.mod_lt _ (by omega), hi.symm⟩) (by omega)
      (by omega))

/-- In a connected graph of order `≥ k + 1`, some vertex off a given `k`-path is adjacent to it. -/
theorem exists_off_adj [Fintype V] {T : SimpleGraph V} (hconn : T.Connected) {k : ℕ}
    {Wf : ℕ → V} {a b : V} (hW : IsPathFn T k Wf a b) (hcard : k + 1 ≤ Fintype.card V) :
    ∃ (w : V) (i : ℕ), i < k ∧ (∀ j, j < k → w ≠ Wf j) ∧ T.Adj w (Wf i) := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Finset V, S = (Finset.range k).image Wf := ⟨_, rfl⟩
  have hScard : S.card ≤ k := by
    rw [hS]
    exact Finset.card_image_le.trans_eq (Finset.card_range k)
  have hmem : ∀ j, j < k → Wf j ∈ S := fun j hj => by
    rw [hS]
    exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
  obtain ⟨v0, hv0⟩ : ∃ v0, v0 ∉ S := by
    by_contra hall
    have hall' : ∀ v, v ∈ S := fun v => by
      by_contra hv
      exact hall ⟨v, hv⟩
    have hu : S = Finset.univ := Finset.eq_univ_iff_forall.mpr hall'
    rw [hu, Finset.card_univ] at hScard
    omega
  obtain ⟨p0, -⟩ := hconn.exists_isPath (Wf 0) v0
  obtain ⟨u1, hu1, v1, hv1, hadj⟩ := exists_adj_of_walk S p0 (hmem 0 hW.pos) hv0
  rw [hS] at hu1
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu1
  exact ⟨v1, i, Finset.mem_range.mp hi, fun j hj e => hv1 (e ▸ hmem j hj), hadj.symm⟩

/-- **Close pairs** (CT-EVEN, FINDINGS R1.6: Lemma E8, Theorem E7, first case of Theorem E10). -/
theorem closePairs_even {k : ℕ} (hk : 6 ≤ k) (heven : Even k) :
    ClosePairs.{u} k (max (k / 4 + 2) ((k / 4 + 1) / 2 + 3)) := by
  intro W _ T hT hcard hpath x y p _ hodd hlen
  obtain ⟨Q, a, b, hQ⟩ := hpath
  obtain ⟨c2⟩ := hT.colorable_two
  let c : T.Coloring Bool := T.recolorOfEquiv finTwoEquiv c2
  have hxy : c x ≠ c y := (odd_length_iff_ne c p).mp hodd
  obtain ⟨Wf, a', b', hW, hnx, hny⟩ := exists_near hT.connected (by omega) hQ p (by omega)
  have hc := isCyc_of_pathFn (by omega) hW
  obtain ⟨w, i0, hi0, hwoff, hwadj⟩ := exists_off_adj hT.connected hW hcard
  have hw : ∀ i, w ≠ (fun i => Wf (i % k)) i := fun i => hwoff _ (Nat.mod_lt _ (by omega))
  have hws : (proc k T 1).Adj w ((fun i => Wf (i % k)) i0) := by
    show (proc k T 1).Adj w (Wf (i0 % k))
    rw [Nat.mod_eq_of_lt hi0]
    exact le_proc k T 1 hwadj
  exact adj_of_cycle c hk heven hc hw hws (near_cases (by omega) hc hnx)
    (near_cases (by omega) hc hny) hxy (le_refl _) (by omega) (by omega)

end Cycbp
