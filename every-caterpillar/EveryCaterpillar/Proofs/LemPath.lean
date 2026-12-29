import FMS1.Defs.RunningTime
import Mathlib.Combinatorics.SimpleGraph.Hasse
import EveryCaterpillar.Support.Copy
import EveryCaterpillar.Support.PathGraphBlocks
import EveryCaterpillar.Support.ForestLists
import EveryCaterpillar.Proofs.LemForestStep
import EveryCaterpillar.Proofs.LemForestBlocks

namespace EveryCaterpillar

open SimpleGraph

/-- A sequence of at least `a` different vertices whose consecutive pairs are edges, except possibly the
first pair `xy`: after one round of the process of `P_a` the pair `xy` is an edge. -/
theorem path_step {V : Type*} [Fintype V] {a : ℕ} (ha : 2 ≤ a) (K : SimpleGraph V) {x y : V}
    {T : List V} (hlen : a ≤ T.length + 2) (hn : (x :: y :: T).Nodup)
    (hc : (y :: T).IsChain K.Adj) : (FMS1.hStep (pathGraph a) K).Adj x y := by
  have hp : (x :: y :: T.take (a - 2)) <+: (x :: y :: T) := by
    simpa using List.take_prefix (a - 2) T
  have hp' : (y :: T.take (a - 2)) <+: (y :: T) := by
    simpa using List.take_prefix (a - 2) T
  refine lem_forest_step (pathGraph a) _ (isPathBlocks_pathGraph (by omega)) K x y
    [x :: y :: T.take (a - 2)] ?_ ?_ ?_ ⟨_, List.mem_singleton.2 rfl, Or.inl ⟨[], T.take (a - 2), rfl⟩⟩
  · have e : (x :: y :: T.take (a - 2)).length = a := by
      simp only [List.length_cons, List.length_take]
      omega
    simp only [List.map_cons, List.map_nil, e, List.length_finRange]
    exact .refl _
  · simpa using hn.sublist hp.sublist
  · intro l hl
    obtain rfl := List.mem_singleton.1 hl
    exact List.isChain_cons_cons.2 ⟨Or.inr (Or.inl ⟨rfl, rfl⟩),
      (hc.infix hp'.isInfix).imp fun _ _ => Or.inl⟩

/-- If the host contains a path on `a ≥ 3` vertices, the process of `P_a` is complete after two
rounds. -/
theorem path_two_rounds {V : Type*} [Fintype V] {a : ℕ} (ha : 3 ≤ a) (H : SimpleGraph V)
    (l : List V) (hla : l.length = a) (hn : l.Nodup) (hc : l.IsChain H.Adj) :
    FMS1.hProcess (pathGraph a) H 2 = ⊤ := by
  have e1 : FMS1.hProcess (pathGraph a) H 1 = FMS1.hStep (pathGraph a) H :=
    hProcess_succ _ H 0
  obtain ⟨hb1, hb2⟩ := lem_forest_blocks (pathGraph a) _ (isPathBlocks_pathGraph (by omega)) H [l]
    (by simp [hla]) (by simpa using hn) (by simpa using hc) l (by simp)
  have hup : ∀ {u v}, (FMS1.hProcess (pathGraph a) H 1).Adj u v →
      (FMS1.hProcess (pathGraph a) H 2).Adj u v :=
    fun h => hProcess_monotone _ H (by norm_num : 1 ≤ 2) h
  have hc1 : l.IsChain (FMS1.hProcess (pathGraph a) H 1).Adj :=
    hc.imp fun _ _ h => hProcess_monotone _ H (Nat.zero_le 1) h
  -- the ends are joined to everything outside after one round
  have hfirst : ∀ (p : V) (T : List V), (p :: T).length = a → (p :: T).Nodup →
      (p :: T).IsChain H.Adj → ∀ w, w ∉ p :: T → (FMS1.hProcess (pathGraph a) H 1).Adj w p := by
    intro p T h1 h2 h3 w hw
    rw [e1]
    exact path_step (by omega) H (by simp at h1; omega) (List.nodup_cons.2 ⟨hw, h2⟩) h3
  have hlast : ∀ (q : V) (T : List V), l = T ++ [q] → ∀ w, w ∉ l →
      (FMS1.hProcess (pathGraph a) H 1).Adj w q := by
    intro q T h w hw
    have hr : l.reverse = q :: T.reverse := by simp [h]
    refine hfirst q T.reverse ?_ ?_ ?_ w ?_
    · rw [← hr, List.length_reverse, hla]
    · rw [← hr]; exact List.nodup_reverse.2 hn
    · rw [← hr]; exact List.isChain_reverse.2 (hc.imp fun _ _ h => h.symm)
    · rw [← hr]; simpa using hw
  -- one vertex on the path, one outside
  have hmix : ∀ x ∈ l, ∀ y, y ∉ l → (FMS1.hProcess (pathGraph a) H 2).Adj y x := by
    intro x hx y hy
    obtain ⟨A, B, h⟩ := List.append_of_mem hx
    rcases A with _ | ⟨p, A⟩
    · rw [List.nil_append] at h
      exact hup (hfirst x B (h ▸ hla) (h ▸ hn) (h ▸ hc) y (h ▸ hy))
    rcases List.eq_nil_or_concat B with rfl | ⟨B, q, rfl⟩
    · exact hup (hlast x (p :: A) h y hy)
    have h' : l = (p :: (A ++ [x])) ++ (B ++ [q]) := by simp [h]
    have hpq : (FMS1.hProcess (pathGraph a) H 1).Adj p q := by
      refine hb1 p (by simp [h]) q (by simp [h]) ?_ (Or.inl (by simp [h]))
      rintro rfl
      rw [h] at hn
      simp at hn
    rw [h'] at hc1
    obtain ⟨c1, c2, -⟩ := List.isChain_append.1 hc1
    have hperm : (x :: (A.reverse ++ p :: q :: B.reverse)).Perm l := by
      classical
      rw [h, List.perm_iff_count]
      intro b
      simp only [List.count_append, List.count_cons, List.count_reverse, List.count_nil,
        List.concat_eq_append]
      omega
    rw [hProcess_succ]
    refine path_step (by omega) _ (T := A.reverse ++ p :: q :: B.reverse) ?_ ?_ ?_
    · have := hperm.length_eq
      simp only [List.length_cons] at this
      omega
    · exact List.nodup_cons.2 ⟨fun hm => hy (hperm.mem_iff.1 hm), hperm.nodup_iff.2 hn⟩
    · have c1' := List.isChain_reverse.2 (c1.imp fun _ _ h => h.symm)
      have c2' := List.isChain_reverse.2 (c2.imp fun _ _ h => h.symm)
      have := isChain_join (l := x :: A.reverse) (l' := B.reverse) (x := p) (y := q)
        (by simpa using c1') hpq (by simpa using c2')
      simpa using this
  refine eq_top_iff.2 fun x y hxy => ?_
  have hxy : x ≠ y := hxy
  by_cases hx : x ∈ l <;> by_cases hy : y ∈ l
  · exact hb2 x hx y hy hxy
  · exact (hmix x hx y hy).symm
  · exact hmix y hy x hx
  · obtain ⟨p, T, rfl⟩ := List.exists_cons_of_ne_nil (l := l) (by rintro rfl; simp at hla; omega)
    rw [hProcess_succ]
    refine path_step (by omega) _ (T := p :: T) (by omega) ?_ ?_
    · exact List.nodup_cons.2 ⟨by simpa [hxy] using hx, List.nodup_cons.2 ⟨hy, hn⟩⟩
    · exact List.isChain_cons_cons.2 ⟨hfirst p T hla hn hc y hy, hc1⟩

/-- Paths. For `a ≥ 3` the process of the path `P_a` on `a` vertices stops within 3 rounds on every host
graph. -/
theorem lem_path {V : Type*} [Fintype V] (a : ℕ) (ha : 3 ≤ a) (G : SimpleGraph V) :
    FMS1.runningTime (pathGraph a) G ≤ 3 := by
  rcases Nat.eq_zero_or_pos (FMS1.runningTime (pathGraph a) G) with h | h
  · omega
  obtain ⟨φ, hinj, hφ⟩ := exists_copy_of_pos h
  have key := path_two_rounds ha (FMS1.hProcess (pathGraph a) G 1) ((List.finRange a).map φ)
    (by simp) ((List.nodup_finRange a).map hinj) ?_
  · refine runningTime_le_of_eq_top ?_
    rw [hProcess_succ, hProcess_succ] at key ⊢
    exact key
  · rw [List.isChain_map]
    exact ((isPathBlocks_pathGraph (by omega)).isChain le_rfl _ (by simp)).imp
      fun u v huv => hφ u v huv

end EveryCaterpillar
