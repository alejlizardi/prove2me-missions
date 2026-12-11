/-
# A spanning tree fills its two sides, then one more round

Source: CT-EVEN, FINDINGS R3.4 (Proposition BIP) and R3.5 (Corollary C), with the statement about
pairs at distance at most `k - 3` in the tree kept as a hypothesis (`hclose`). For `k = 6` that
hypothesis is Lemma K6 (R3.3); for `k ≥ 8` it is Theorem E7 with Lemma E8 (R1). Neither is
formalised yet.

* `exists_tree_through` : a connected graph has a spanning tree through a given `k`-path.
* `adj_of_sides`        : in a connected 2-coloured graph on at most `D_ρ + 1` vertices, every pair
                          with different colours is an edge after `ρ` rounds (Lemma H for far pairs).
* `bip_or_complete`     : a connected graph with a `k`-path on at most `D_ρ + 1` vertices is complete
                          bipartite on its sides after `ρ` rounds if it is bipartite, and complete
                          after `ρ + 1` rounds otherwise (Theorem D).

Status: 0 `sorry`, 0 `axiom`; `adj_of_sides` and `bip_or_complete` are conditional on `hclose`.
-/
import CycbpEven.TheoremD
import CycbpEven.Hops
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

/-! ### A spanning tree through a path -/

/-- The graph with the edges `R i — R (i+1)`, `i < j`. -/
def lineGraph (R : ℕ → V) : ℕ → SimpleGraph V
  | 0 => ⊥
  | j + 1 => lineGraph R j ⊔ edge (R j) (R (j + 1))

theorem lineGraph_adj_mem {R : ℕ → V} :
    ∀ (j : ℕ) {a b : V}, (lineGraph R j).Adj a b → ∃ i, i ≤ j ∧ R i = b
  | 0, _, _, h => absurd h (by simp [lineGraph])
  | j + 1, a, b, h => by
    rcases (sup_adj _ _ _ _).mp h with h | h
    · obtain ⟨i, hi, e⟩ := lineGraph_adj_mem j h
      exact ⟨i, by omega, e⟩
    · rw [edge_adj] at h
      rcases h.1 with ⟨-, e⟩ | ⟨-, e⟩
      · exact ⟨j + 1, le_refl _, e.symm⟩
      · exact ⟨j, by omega, e.symm⟩

theorem reachable_imp {G : SimpleGraph V} {a b : V} (h : G.Reachable a b) :
    a = b ∨ ∃ w, G.Adj w b := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact Or.inl rfl
  | cons hadj q ih =>
    rcases ih with rfl | hw
    · exact Or.inr ⟨_, hadj⟩
    · exact Or.inr hw

theorem lineGraph_isAcyclic {R : ℕ → V} {N : ℕ}
    (hinj : ∀ i j, i ≤ N → j ≤ N → R i = R j → i = j) :
    ∀ j, j ≤ N → (lineGraph R j).IsAcyclic
  | 0, _ => isAcyclic_bot
  | j + 1, hj => by
    refine IsAcyclic.sup_edge_of_not_reachable (fun hr => ?_)
      (lineGraph_isAcyclic hinj j (by omega))
    rcases reachable_imp hr with e | ⟨w, hw⟩
    · have := hinj _ _ (by omega) (by omega) e
      omega
    · obtain ⟨i, hi, e⟩ := lineGraph_adj_mem j hw
      have := hinj _ _ (by omega) (by omega) e
      omega

theorem lineGraph_le {H : SimpleGraph V} {R : ℕ → V} {k : ℕ} {a b : V}
    (hR : IsPathFn H k R a b) : ∀ j, j + 1 ≤ k → lineGraph R j ≤ H
  | 0, _ => bot_le
  | j + 1, hj => sup_le (lineGraph_le hR j (by omega)) (by
      intro x y hxy
      rw [edge_adj] at hxy
      rcases hxy.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hR.adj j (by omega)
      · exact (hR.adj j (by omega)).symm)

theorem lineGraph_adj {R : ℕ → V} {N : ℕ} (hinj : ∀ i j, i ≤ N → j ≤ N → R i = R j → i = j) :
    ∀ j i, i < j → j ≤ N → (lineGraph R j).Adj (R i) (R (i + 1))
  | 0, _, hi, _ => absurd hi (by omega)
  | j + 1, i, hi, hj => by
    refine (sup_adj _ _ _ _).mpr ?_
    by_cases hij : i < j
    · exact Or.inl (lineGraph_adj hinj j i hij (by omega))
    · obtain rfl : i = j := by omega
      refine Or.inr ((edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl, rfl⟩, fun e => ?_⟩)
      have := hinj _ _ (by omega) (by omega) e
      omega

/-- A connected graph has a spanning tree that contains a given `k`-path. -/
theorem exists_tree_through {H : SimpleGraph V} (hconn : H.Connected) {k : ℕ} {R : ℕ → V}
    {a b : V} (hR : IsPathFn H k R a b) :
    ∃ T : SimpleGraph V, T ≤ H ∧ T.IsTree ∧ IsPathFn T k R a b := by
  have hpos := hR.pos
  have hinj : ∀ i j, i ≤ k - 1 → j ≤ k - 1 → R i = R j → i = j := fun i j hi hj e =>
    hR.inj i j (by omega) (by omega) e
  obtain ⟨T, hLT, hTH, hT⟩ := hconn.exists_isTree_le_of_le_of_isAcyclic
    (lineGraph_le hR (k - 1) (by omega)) (lineGraph_isAcyclic hinj (k - 1) (le_refl _))
  exact ⟨T, hTH, hT, ⟨hR.pos, hR.start, hR.stop,
    fun i hi => hLT (lineGraph_adj hinj (k - 1) i (by omega) (le_refl _)), hR.inj⟩⟩

/-! ### Filling the sides -/

theorem odd_length_iff_ne {G : SimpleGraph V} (c : G.Coloring Bool) {x y : V} (p : G.Walk x y) :
    Odd p.length ↔ c x ≠ c y := by
  rw [c.odd_length_iff_not_congr p]
  cases c x <;> cases c y <;> simp

/-- `D_ρ = (k-1)^(ρ-2) · ((k-1)² + 4(k-1) - 3)/2`. -/
def Dbd (k ρ : ℕ) : ℕ := (k - 1) ^ (ρ - 2) * (((k - 1) ^ 2 + 4 * (k - 1) - 3) / 2)

/-- Proposition BIP, with the close pairs as a hypothesis: in a connected graph `T` with a proper
2-colouring and at most `D_ρ + 1` vertices, if every pair joined by a path of `T` with an odd number
`< k - 1` of edges is an edge of `T_ρ`, then every pair with different colours is. -/
theorem adj_of_sides {k : ℕ} (hk : 4 ≤ k) (heven : Even k) [Fintype V] {T : SimpleGraph V}
    (hconn : T.Connected) (c : T.Coloring Bool) {ρ : ℕ} (hρ : 2 ≤ ρ)
    (hcard : Fintype.card V ≤ Dbd k ρ + 1)
    (hclose : ∀ x y (p : T.Walk x y), p.IsPath → Odd p.length → p.length < k - 1 →
      (proc k T ρ).Adj x y)
    {x y : V} (hxy : c x ≠ c y) : (proc k T ρ).Adj x y := by
  obtain ⟨p, hp⟩ := hconn.exists_isPath x y
  have hodd : Odd p.length := (odd_length_iff_ne c p).mpr hxy
  by_cases hlt : p.length < k - 1
  · exact hclose x y p hp hodd hlt
  · obtain ⟨u, hu⟩ := HasKPath.exists_isPathFn (G := T) (k := p.length + 1) ⟨p, hp, rfl⟩
    have hlen := hp.length_lt
    unfold Dbd at hcard
    exact adj_of_odd_path hk heven hu (Nat.odd_iff.mp hodd) (by omega) hρ (by omega)

/-- Corollary C, with the close pairs as a hypothesis. Let `k ≥ 6` be even and `H` a connected graph
with a `k`-path and at most `D_ρ + 1` vertices, `ρ ≥ 2`. If in every spanning tree through that
`k`-path the pairs joined by a tree path with an odd number `< k - 1` of edges are edges after `ρ`
rounds of the process on the tree, then: every proper 2-colouring of `H` has all its bichromatic
pairs joined after `ρ` rounds, and if `H` is not bipartite it is complete after `ρ + 1` rounds. -/
theorem bip_or_complete {k : ℕ} (hk : 6 ≤ k) (heven : Even k) [Fintype V] {H : SimpleGraph V}
    (hconn : H.Connected) {R : ℕ → V} {a b : V} (hR : IsPathFn H k R a b) {ρ : ℕ} (hρ : 2 ≤ ρ)
    (hcard : Fintype.card V ≤ Dbd k ρ + 1)
    (hclose : ∀ T : SimpleGraph V, T ≤ H → T.IsTree → IsPathFn T k R a b →
      ∀ x y (p : T.Walk x y), p.IsPath → Odd p.length → p.length < k - 1 → (proc k T ρ).Adj x y) :
    (∀ cH : H.Coloring Bool, ∀ x y, cH x ≠ cH y → (proc k H ρ).Adj x y) ∧
      (¬ H.Colorable 2 → proc k H (ρ + 1) = ⊤) := by
  obtain ⟨T, hTH, hT, hRT⟩ := exists_tree_through hconn hR
  obtain ⟨c2⟩ := hT.colorable_two
  let c : T.Coloring Bool := T.recolorOfEquiv finTwoEquiv c2
  have hTfull : ∀ x y, c x ≠ c y → (proc k H ρ).Adj x y := fun x y hxy =>
    proc_le_proc hTH ρ (adj_of_sides (by omega) heven hT.connected c hρ hcard
      (hclose T hTH hT hRT) hxy)
  refine ⟨fun cH x y hxy => ?_, fun hnb => ?_⟩
  · refine hTfull x y ?_
    obtain ⟨p, -⟩ := hT.connected.exists_isPath x y
    let cH' : T.Coloring Bool := Coloring.mk (fun v => cH v) (fun h => cH.valid (hTH h))
    exact (odd_length_iff_ne c p).mp ((odd_length_iff_ne cH' p).mpr hxy)
  · have hex : ∃ u v, H.Adj u v ∧ c u = c v := by
      by_contra hno
      have cH : H.Coloring Bool :=
        Coloring.mk (fun v => c v) (fun {u v} h heq => hno ⟨u, v, h, heq⟩)
      have := cH.colorable
      rw [Fintype.card_bool] at this
      exact hnb this
    obtain ⟨u, v, huv, hcuv⟩ := hex
    exact proc_succ_eq_top_of_sides hk heven (fun v => c v) hR
      (fun i hi => c.valid (hRT.adj i hi)) huv hcuv hρ hTfull

end Cycbp
