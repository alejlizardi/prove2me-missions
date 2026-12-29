import FMS1.Support.StepBridge
import FMS1.Defs.MaxRunningTime

/-!
# General facts about the `T`-bootstrap process, for an arbitrary graph `T`
-/

namespace EveryCaterpillar

open SimpleGraph

variable {V W : Type*} [Fintype V]

/-- A pair `x ≠ y` that is no edge of `G` is added in one round iff there is an injective map
`f` from the vertices of `T` that sends every edge of `T` to an edge of `G` or to the pair `xy`,
and sends some edge of `T` to `xy`: a copy of `T` in `G + xy` that uses `xy`. -/
theorem hStep_adj_iff (T : SimpleGraph W) (G : SimpleGraph V) {x y : V} (hne : x ≠ y)
    (hxy : ¬ G.Adj x y) :
    (FMS1.hStep T G).Adj x y ↔ ∃ f : W → V, Function.Injective f ∧
      (∀ a b, T.Adj a b → G.Adj (f a) (f b) ∨ (f a = x ∧ f b = y) ∨ (f a = y ∧ f b = x)) ∧
      ∃ a b, T.Adj a b ∧ f a = x ∧ f b = y := by
  have hG' : ∀ u v, (G ⊔ fromEdgeSet {s(x, y)}).Adj u v ↔
      G.Adj u v ∨ (u = x ∧ v = y) ∨ (u = y ∧ v = x) := by
    intro u v
    rw [sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr h.1
    · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hne⟩
      · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, hne.symm⟩
  have h1 : (FMS1.hStep T G).Adj x y ↔
      G.copyCount T < (G ⊔ fromEdgeSet {s(x, y)}).copyCount T := by
    show (G ⊔ fromEdgeSet {e : Sym2 V |
      (G ⊔ fromEdgeSet {e}).copyCount T > G.copyCount T}).Adj x y ↔ _
    rw [sup_adj, fromEdgeSet_adj, Set.mem_ofPred_eq, gt_iff_lt]
    simp [hxy, hne]
  rw [h1, FMS1.StepBridge.copyCount_lt_iff le_sup_left]
  constructor
  · rintro ⟨S, ⟨e⟩, u, v, huv, hn⟩
    have hS : S.Adj x y := by
      rcases (hG' u v).1 (S.adj_sub huv) with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd h hn
      · exact huv
      · exact huv.symm
    refine ⟨fun a => (e a).val, fun a b h => e.injective (Subtype.ext h), fun a b hab => ?_,
      e.symm ⟨x, S.edge_vert hS⟩, e.symm ⟨y, S.edge_vert hS.symm⟩, ?_, by simp, by simp⟩
    · exact (hG' _ _).1 (S.adj_sub ((e.map_adj_iff).2 hab))
    · exact (e.symm.map_adj_iff).2 hS
  · rintro ⟨f, hf, hadj, a, b, hab, ha, hb⟩
    let c : Copy T (G ⊔ fromEdgeSet {s(x, y)}) :=
      ⟨⟨f, fun {a b} h => (hG' _ _).2 (hadj a b h)⟩, hf⟩
    refine ⟨c.toSubgraph, ⟨c.isoToSubgraph⟩, x, y, ?_, hxy⟩
    simp only [Copy.toSubgraph, Subgraph.map_adj, Relation.Map, Subgraph.top_adj]
    exact ⟨a, b, hab, ha, hb⟩


/-- One round only adds edges. -/
theorem le_hStep (T : SimpleGraph W) (G : SimpleGraph V) : G ≤ FMS1.hStep T G :=
  le_sup_left

/-- `G_{i+1}` is one round applied to `G_i`. -/
theorem hProcess_succ (T : SimpleGraph W) (G : SimpleGraph V) (i : ℕ) :
    FMS1.hProcess T G (i + 1) = FMS1.hStep T (FMS1.hProcess T G i) := by
  rw [FMS1.hProcess, FMS1.hProcess, Function.iterate_succ_apply']

/-- `G_i` is contained in `G_j` for `i ≤ j`. -/
theorem hProcess_monotone (T : SimpleGraph W) (G : SimpleGraph V) :
    Monotone (FMS1.hProcess T G) :=
  monotone_nat_of_le_succ fun i => by rw [hProcess_succ]; exact le_hStep T _

/-- If `G_j = G_{j+1}`, the running time is at most `j`. -/
theorem runningTime_le_of_eq {T : SimpleGraph W} {G : SimpleGraph V} {j : ℕ}
    (h : FMS1.hProcess T G j = FMS1.hProcess T G (j + 1)) : FMS1.runningTime T G ≤ j :=
  Nat.sInf_le h

/-- If `G_j` is complete, the running time is at most `j`. -/
theorem runningTime_le_of_eq_top {T : SimpleGraph W} {G : SimpleGraph V} {j : ℕ}
    (h : FMS1.hProcess T G j = ⊤) : FMS1.runningTime T G ≤ j :=
  runningTime_le_of_eq
    (h.trans (top_le_iff.1 (h ▸ hProcess_monotone T G (Nat.le_succ j))).symm)

/-- Before the running time every round changes the graph. -/
theorem hProcess_ne_succ {T : SimpleGraph W} {G : SimpleGraph V} {i : ℕ}
    (h : i < FMS1.runningTime T G) : FMS1.hProcess T G i ≠ FMS1.hProcess T G (i + 1) :=
  fun he => absurd (runningTime_le_of_eq he) (not_le.2 h)

/-- Before the running time every round adds some pair. -/
theorem exists_new_adj {T : SimpleGraph W} {G : SimpleGraph V} {i : ℕ}
    (h : i < FMS1.runningTime T G) :
    ∃ x y, ¬ (FMS1.hProcess T G i).Adj x y ∧ (FMS1.hStep T (FMS1.hProcess T G i)).Adj x y := by
  by_contra hno
  push Not at hno
  refine hProcess_ne_succ h (le_antisymm (hProcess_monotone T G (Nat.le_succ i)) ?_)
  rw [hProcess_succ]
  intro x y hxy
  by_contra hn
  exact hno x y hn hxy

/-- A bound on the running time from every start graph bounds the maximum running time. -/
theorem maxRunningTime_le {T : SimpleGraph W} {n m : ℕ}
    (h : ∀ G : SimpleGraph (Fin n), FMS1.runningTime T G ≤ m) : FMS1.maxRunningTime T n ≤ m :=
  Finset.sup'_le _ _ fun G _ => h G

end EveryCaterpillar
