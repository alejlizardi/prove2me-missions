import FMS1.Defs.HProcess
import FMS1.Cycbp.Basic
import FMS1.Cycbp.PathFn
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Support `sup.step_bridge`: the copy-counting `C_k` step equals the path-based step

For `k ≥ 3` and a graph `G` on a finite vertex type, the paper's one-step operator of the
`C_k`-process (adding every pair whose addition increases the number of copies of `C_k`) is the
path-based step `Cycbp.step k`: add `xy` (`x ≠ y`) iff `G` has a simple path on `k` vertices from
`x` to `y`.
-/

namespace FMS1

open SimpleGraph

namespace StepBridge

/-- Adjacency in the `k`-cycle, on natural-number indices. -/
def CAdj (k i j : ℕ) : Prop :=
  i + 1 = j ∨ j + 1 = i ∨ (i = 0 ∧ j + 1 = k) ∨ (j = 0 ∧ i + 1 = k)

lemma mod_eq_one_iff {k a b : ℕ} (hk : 3 ≤ k) (ha : a < k) (hb : b < k) :
    (k - b + a) % k = 1 ↔ a = b + 1 ∨ (a = 0 ∧ b + 1 = k) := by
  by_cases hab : b ≤ a
  · rw [show k - b + a = (a - b) + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

lemma cycleGraph_adj_iff {k : ℕ} (hk : 3 ≤ k) (u v : Fin k) :
    (cycleGraph k).Adj u v ↔ CAdj k u.val v.val := by
  rw [cycleGraph_adj', Fin.val_sub, Fin.val_sub, mod_eq_one_iff hk u.2 v.2,
    mod_eq_one_iff hk v.2 u.2, CAdj]
  omega

variable {V : Type*}

/-- Going once around the cycle, starting at `b` and ending at `a`, where `b` follows `a`. -/
lemma pathAround {k : ℕ} (hk : 3 ≤ k) {G G' : SimpleGraph V} (c : ℕ → V)
    (hinj : ∀ i j, i < k → j < k → c i = c j → i = j)
    (hadj : ∀ i j, i < k → j < k → CAdj k i j → G'.Adj (c i) (c j)) {a b : ℕ} (ha : a < k)
    (hb : b < k) (hab : b = a + 1 ∨ (b = 0 ∧ a + 1 = k))
    (hnew : ∀ u v, G'.Adj u v → ¬ G.Adj u v → (u = c a ∧ v = c b) ∨ (u = c b ∧ v = c a)) :
    Cycbp.HasKPath G k (c b) (c a) := by
  let idx : ℕ → ℕ := fun t => if b + t < k then b + t else b + t - k
  have hidx : ∀ t, t < k → idx t < k := fun t ht => by
    simp only [idx]; split_ifs <;> omega
  refine Cycbp.IsPathFn.hasKPath (f := fun t => c (idx t)) ⟨by omega, ?_, ?_, ?_, ?_⟩
  · simp only [idx]; rw [if_pos (by omega), Nat.add_zero]
  · show c (idx (k - 1)) = c a
    congr 1
    simp only [idx]; split_ifs <;> omega
  · intro t ht
    have hi := hidx t (by omega)
    have hj := hidx (t + 1) ht
    have hc : CAdj k (idx t) (idx (t + 1)) := by
      simp only [CAdj, idx]; split_ifs <;> omega
    have h' := hadj _ _ hi hj hc
    by_contra hn
    rcases hnew _ _ h' hn with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · have := hinj _ _ hi ha e1
      have := hinj _ _ hj hb e2
      simp only [idx] at *; split_ifs at * <;> omega
    · have := hinj _ _ hi hb e1
      have := hinj _ _ hj ha e2
      simp only [idx] at *; split_ifs at * <;> omega
  · intro i j hi hj e
    have := hinj _ _ (hidx i hi) (hidx j hj) e
    simp only [idx] at this; split_ifs at this <;> omega

/-- A copy of `C_k` in `G'` that uses the edge `xy` (all other edges of `G'` being edges of `G`)
yields a `k`-vertex path from `x` to `y` in `G`. -/
lemma hasKPath_of_iso {k : ℕ} (hk : 3 ≤ k) {G G' : SimpleGraph V} {x y : V} (S : G'.Subgraph)
    (e : cycleGraph k ≃g S.coe) (hS : S.Adj x y)
    (hnew : ∀ u v, G'.Adj u v → ¬ G.Adj u v → (u = x ∧ v = y) ∨ (u = y ∧ v = x)) :
    Cycbp.HasKPath G k x y := by
  classical
  have hx : x ∈ S.verts := S.edge_vert hS
  have hy : y ∈ S.verts := S.edge_vert hS.symm
  let c : ℕ → V := fun n => if h : n < k then (e ⟨n, h⟩).val else x
  have hc : ∀ (i : Fin k), c i.val = (e i).val := fun i => by simp [c, i.2]
  let a := e.symm ⟨x, hx⟩
  let b := e.symm ⟨y, hy⟩
  have hca : c a.val = x := by rw [hc]; simp [a]
  have hcb : c b.val = y := by rw [hc]; simp [b]
  have hinj : ∀ i j, i < k → j < k → c i = c j → i = j := fun i j hi hj h => by
    have h1 := hc ⟨i, hi⟩
    have h2 := hc ⟨j, hj⟩
    simp only at h1 h2
    rw [h1, h2] at h
    have := e.injective (Subtype.ext h)
    simpa using this
  have hadj : ∀ i j, i < k → j < k → CAdj k i j → G'.Adj (c i) (c j) := fun i j hi hj h => by
    have h1 := hc ⟨i, hi⟩
    have h2 := hc ⟨j, hj⟩
    simp only at h1 h2
    rw [h1, h2]
    have hC : (cycleGraph k).Adj ⟨i, hi⟩ ⟨j, hj⟩ := (cycleGraph_adj_iff hk _ _).2 h
    exact S.adj_sub ((e.map_adj_iff).2 hC)
  have hab : CAdj k a.val b.val := by
    rw [← cycleGraph_adj_iff hk]
    exact (e.symm.map_adj_iff).2 hS
  rw [← hca, ← hcb] at hnew ⊢
  rcases hab with h | h | h | h
  · exact (pathAround hk c hinj hadj a.2 b.2 (Or.inl h.symm) hnew).symm
  · exact pathAround hk c hinj hadj b.2 a.2 (Or.inl h.symm)
      (fun u v h1 h2 => (hnew u v h1 h2).symm)
  · exact pathAround hk c hinj hadj b.2 a.2 (Or.inr ⟨h.1, h.2⟩)
      (fun u v h1 h2 => (hnew u v h1 h2).symm)
  · exact (pathAround hk c hinj hadj a.2 b.2 (Or.inr ⟨h.1, h.2⟩) hnew).symm

/-- A `k`-vertex path from `x` to `y` in `G` plus the edge `xy` is a copy of `C_k` in
`G ⊔ fromEdgeSet {s(x, y)}`. -/
lemma copy_of_hasKPath {k : ℕ} (hk : 3 ≤ k) {G : SimpleGraph V} {x y : V}
    (hp : Cycbp.HasKPath G k x y) :
    ∃ S : (G ⊔ fromEdgeSet {s(x, y)}).Subgraph, Nonempty (cycleGraph k ≃g S.coe) ∧ S.Adj x y := by
  obtain ⟨g, hg⟩ := hp.exists_isPathFn
  have hxy : x ≠ y := fun h => by
    have := hg.inj 0 (k - 1) (by omega) (by omega) (by rw [hg.start, hg.stop, h])
    omega
  let f : cycleGraph k →g (G ⊔ fromEdgeSet {s(x, y)}) :=
    { toFun := fun i => g i.val
      map_rel' := fun {i j} h => by
        rw [cycleGraph_adj_iff hk] at h
        simp only [sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff]
        rcases h with h | h | h | h
        · exact Or.inl (by rw [← h]; exact hg.adj _ (by omega))
        · exact Or.inl (by rw [← h]; exact (hg.adj _ (by omega)).symm)
        · right
          rw [h.1, show j.val = k - 1 by omega, hg.start, hg.stop]
          exact ⟨rfl, hxy⟩
        · right
          rw [h.1, show i.val = k - 1 by omega, hg.start, hg.stop]
          exact ⟨Sym2.eq_swap, hxy.symm⟩ }
  have hf : Function.Injective f := fun i j h => Fin.ext (hg.inj _ _ i.2 j.2 h)
  let c : Copy (cycleGraph k) (G ⊔ fromEdgeSet {s(x, y)}) := ⟨f, hf⟩
  refine ⟨c.toSubgraph, ⟨c.isoToSubgraph⟩, ?_⟩
  simp only [Copy.toSubgraph, Subgraph.map_adj, Relation.Map, Subgraph.top_adj]
  refine ⟨⟨0, by omega⟩, ⟨k - 1, by omega⟩, ?_, ?_, ?_⟩
  · rw [cycleGraph_adj_iff hk]
    show CAdj k 0 (k - 1)
    exact Or.inr (Or.inr (Or.inl ⟨rfl, Nat.sub_add_cancel (by omega)⟩))
  · exact hg.start
  · exact hg.stop

variable [Fintype V] {W : Type*}

lemma copyCount_eq_natCard (G : SimpleGraph V) (H : SimpleGraph W) :
    G.copyCount H = Nat.card {S : G.Subgraph // Nonempty (H ≃g S.coe)} := by
  classical
  rw [copyCount, Nat.card_eq_fintype_card, Fintype.card_subtype]

lemma copyCount_lt_iff {G G' : SimpleGraph V} (h : G ≤ G') (H : SimpleGraph W) :
    G.copyCount H < G'.copyCount H ↔
      ∃ S : G'.Subgraph, Nonempty (H ≃g S.coe) ∧ ∃ u v, S.Adj u v ∧ ¬ G.Adj u v := by
  classical
  rw [copyCount_eq_natCard, copyCount_eq_natCard]
  have key : ∀ S : G.Subgraph, (S.map (Copy.ofLE G G' h).toHom).verts = S.verts ∧
      ∀ u v, (S.map (Copy.ofLE G G' h).toHom).Adj u v ↔ S.Adj u v := fun S => by
    refine ⟨?_, fun u v => ?_⟩
    · simp [Subgraph.map_verts]
    · simp [Subgraph.map_adj, Relation.Map]
  let φ : {S : G.Subgraph // Nonempty (H ≃g S.coe)} →
      {S : G'.Subgraph // Nonempty (H ≃g S.coe)} :=
    fun S => ⟨S.1.map (Copy.ofLE G G' h).toHom,
      ⟨((Copy.ofLE G G' h).isoSubgraphMap S.1).comp S.2.some⟩⟩
  have hφ : Function.Injective φ := by
    intro S T hST
    have h1 := congrArg Subtype.val hST
    apply Subtype.ext
    apply Subgraph.ext
    · have := congrArg Subgraph.verts h1
      rwa [(key _).1, (key _).1] at this
    · funext u v
      have := congrFun (congrFun (congrArg Subgraph.Adj h1) u) v
      rw [(key _).2, (key _).2] at this
      exact propext ⟨fun h => this ▸ h, fun h => this ▸ h⟩
  have himg : ∀ T, (∃ S, φ S = T) ↔ ∀ u v, T.1.Adj u v → G.Adj u v := by
    intro T
    constructor
    · rintro ⟨S, rfl⟩ u v huv
      simp only [φ] at huv
      rw [(key _).2] at huv
      exact S.1.adj_sub huv
    · intro hT
      let T' : G.Subgraph :=
        { verts := T.1.verts
          Adj := T.1.Adj
          adj_sub := fun huv => hT _ _ huv
          edge_vert := T.1.edge_vert
          symm := T.1.symm }
      refine ⟨⟨T', T.2⟩, ?_⟩
      apply Subtype.ext
      apply Subgraph.ext
      · exact (key T').1
      · funext u v
        exact propext ((key T').2 u v)
  constructor
  · intro hlt
    by_contra hno
    push Not at hno
    have hsurj : Function.Surjective φ := fun T =>
      (himg T).2 (fun u v huv => hno T.1 T.2 u v huv)
    have := Nat.card_congr (Equiv.ofBijective φ ⟨hφ, hsurj⟩)
    omega
  · rintro ⟨S, hS, u, v, huv, hn⟩
    have hns : ¬ Function.Surjective φ := fun hs => by
      obtain ⟨R, hR⟩ := hs ⟨S, hS⟩
      exact hn ((himg ⟨S, hS⟩).1 ⟨R, hR⟩ u v huv)
    have := Fintype.card_lt_of_injective_not_surjective φ hφ hns
    rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]

end StepBridge

open StepBridge

/-- For `k ≥ 3`, `hStep (cycleGraph k) G = Cycbp.step k G`. -/
theorem hStep_cycleGraph_eq_step {V : Type*} [Fintype V] (k : ℕ) (hk : 3 ≤ k)
    (G : SimpleGraph V) : hStep (cycleGraph k) G = Cycbp.step k G := by
  ext x y
  show (G ⊔ fromEdgeSet {e : Sym2 V |
      (G ⊔ fromEdgeSet {e}).copyCount (cycleGraph k) > G.copyCount (cycleGraph k)}).Adj x y ↔
    G.Adj x y ∨ (x ≠ y ∧ Cycbp.HasKPath G k x y)
  rw [sup_adj, fromEdgeSet_adj, Set.mem_ofPred_eq, gt_iff_lt,
    copyCount_lt_iff le_sup_left]
  by_cases hxy : G.Adj x y
  · simp [hxy]
  by_cases hne : x = y
  · simp [hne]
  simp only [hxy, false_or, hne, ne_eq, not_false_eq_true, and_true, true_and]
  have hnew : ∀ u v, (G ⊔ fromEdgeSet {s(x, y)}).Adj u v → ¬ G.Adj u v →
      (u = x ∧ v = y) ∨ (u = y ∧ v = x) := fun u v h1 h2 => by
    rw [sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at h1
    rcases h1 with h1 | h1
    · exact absurd h1 h2
    · exact h1.1
  constructor
  · rintro ⟨S, ⟨e⟩, u, v, huv, hn⟩
    have hS : S.Adj x y := by
      rcases hnew u v (S.adj_sub huv) hn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact huv
      · exact huv.symm
    exact hasKPath_of_iso hk S e hS hnew
  · intro hp
    obtain ⟨S, hS, hSxy⟩ := copy_of_hasKPath hk hp
    exact ⟨S, hS, x, y, hSxy, hxy⟩

end FMS1
