import FMS1.Defs.RunningTime
import EveryCaterpillar.Defs.PathBlocks
import EveryCaterpillar.Support.Process
import EveryCaterpillar.Support.ForestLists
import EveryCaterpillar.Proofs.LemForestStep
import EveryCaterpillar.Proofs.LemForestBlocks

namespace EveryCaterpillar

open SimpleGraph

/-- The lists `A` of the forest are regrouped to lists `B` of the same lengths and with the same
entries, the other lists `R` are kept. -/
theorem hStep_adj_of_regroup {S : Type*} [Fintype S] (F : SimpleGraph S) (P : List (List S))
    (hP : IsPathBlocks F P) (H : SimpleGraph S) (x y : S) (A B R : List (List S))
    (hp : P.Perm (A ++ R)) (hlen : (B.map List.length).Perm (A.map List.length))
    (hfl : B.flatten.Perm A.flatten) (hR : ∀ l ∈ R, l.IsChain H.Adj)
    (hB : ∀ l ∈ B, l.IsChain fun u v => H.Adj u v ∨ (u = x ∧ v = y) ∨ (u = y ∧ v = x))
    (hxy : ∃ l ∈ B, Consec l x y) : (FMS1.hStep F H).Adj x y := by
  refine lem_forest_step F P hP H x y (B ++ R) ?_ ?_ ?_ ?_
  · refine List.Perm.trans ?_ (hp.map List.length).symm
    rw [List.map_append, List.map_append]
    exact hlen.append_right _
  · have h : (B ++ R).flatten.Perm P.flatten := by
      refine List.Perm.trans ?_ hp.flatten.symm
      rw [List.flatten_append, List.flatten_append]
      exact hfl.append_right _
    exact h.nodup_iff.2 hP.nodup
  · intro l hl
    rcases List.mem_append.1 hl with h | h
    · exact hB l h
    · exact (hR l h).imp fun _ _ => Or.inl
  · obtain ⟨l, hl, h⟩ := hxy
    exact ⟨l, List.mem_append_left _ hl, h⟩

/-- Round 2 of L8(c): if the blocks are cliques, all pairs between a block `K` and a longer block `K'`
are added. -/
theorem unequal_round_two {S : Type*} [Fintype S] (F : SimpleGraph S) (P : List (List S))
    (hP : IsPathBlocks F P) (H : SimpleGraph S)
    (hcl : ∀ l ∈ P, ∀ u ∈ l, ∀ v ∈ l, u ≠ v → H.Adj u v) (K K' : List S) (hK : K ∈ P)
    (hK' : K' ∈ P) (hlt : K.length < K'.length) (x y : S) (hx : x ∈ K) (hy : y ∈ K') :
    (FMS1.hStep F H).Adj x y := by
  have hnd : ∀ l ∈ P, l.Nodup := (List.nodup_flatten.1 hP.nodup).1
  obtain ⟨R, hR⟩ := exists_perm_cons_cons hK hK' (by rintro rfl; omega)
  obtain ⟨K0, h0⟩ := exists_perm_cons hx
  obtain ⟨M, hM⟩ := exists_perm_cons hy
  have l0 := h0.length_eq
  have lM := hM.length_eq
  rw [List.length_cons] at l0 lM
  have c0 : (K0 ++ [x]).IsChain H.Adj := by
    have hp : K.Perm (K0 ++ [x]) := h0.trans (List.perm_append_singleton x K0).symm
    exact isChain_of_clique (hp.nodup_iff.1 (hnd K hK)) fun u hu v hv =>
      hcl K hK u (hp.mem_iff.2 hu) v (hp.mem_iff.2 hv)
  have cM : (y :: M).IsChain H.Adj :=
    isChain_of_clique (hM.nodup_iff.1 (hnd K' hK')) fun u hu v hv =>
      hcl K' hK' u (hM.mem_iff.2 hu) v (hM.mem_iff.2 hv)
  -- the first `n` entries of `M` go to the long sequence
  obtain ⟨n, hn⟩ : ∃ n, n + K.length + 1 = K'.length := ⟨K'.length - K.length - 1, by omega⟩
  have hsplit : (y :: M.take n) ++ M.drop n = y :: M := by
    rw [List.cons_append, List.take_append_drop]
  have c1 : (y :: M.take n).IsChain H.Adj :=
    cM.infix ⟨[], M.drop n, by rw [List.nil_append, hsplit]⟩
  have c2 : (M.drop n).IsChain H.Adj := cM.infix ⟨y :: M.take n, [], by rw [List.append_nil, hsplit]⟩
  refine hStep_adj_of_regroup F P hP H x y [K, K'] [K0 ++ x :: y :: M.take n, M.drop n] R hR
    ?_ ?_ ?_ ?_ ⟨_, List.mem_cons_self, Or.inl ⟨K0, M.take n, by simp⟩⟩
  · have e1 : (K0 ++ x :: y :: M.take n).length = K'.length := by
      simp only [List.length_append, List.length_cons, List.length_take]
      omega
    have e2 : (M.drop n).length = K.length := by
      rw [List.length_drop]
      omega
    simp only [List.map_cons, List.map_nil, e1, e2]
    exact List.Perm.swap _ _ _
  · have e : [K0 ++ x :: y :: M.take n, M.drop n].flatten = K0 ++ x :: (y :: M) := by
      rw [← hsplit]
      simp
    rw [e]
    have e' : [K, K'].flatten = K ++ K' := by simp
    rw [e']
    exact List.perm_middle.trans ((h0.append hM).symm)
  · intro l hl
    exact isChain_of_clique (hnd l (hR.mem_iff.2 (by simp [hl]))) (hcl l (hR.mem_iff.2 (by simp [hl])))
  · intro l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact isChain_join (c0.imp fun _ _ => Or.inl) (Or.inr (Or.inl ⟨rfl, rfl⟩))
        (c1.imp fun _ _ => Or.inl)
    · exact c2.imp fun _ _ => Or.inl

/-- Round 3 of L8(c): all pairs between two blocks `K`, `K'` of the same length are added, if there is a
block `C` of another length that is completely joined to both. -/
theorem unequal_round_three {S : Type*} [Fintype S] (F : SimpleGraph S) (P : List (List S))
    (hP : IsPathBlocks F P) (H : SimpleGraph S)
    (hcl : ∀ l ∈ P, ∀ u ∈ l, ∀ v ∈ l, u ≠ v → H.Adj u v)
    (hcr : ∀ l ∈ P, ∀ l' ∈ P, l.length ≠ l'.length → ∀ u ∈ l, ∀ v ∈ l', H.Adj u v)
    (K K' C : List S) (hK : K ∈ P) (hK' : K' ∈ P) (hC : C ∈ P) (hne : K ≠ K')
    (hKK : K.length = K'.length) (hKC : K.length ≠ C.length)
    (x y : S) (hx : x ∈ K) (hy : y ∈ K') : (FMS1.hStep F H).Adj x y := by
  have hnd : ∀ l ∈ P, l.Nodup := (List.nodup_flatten.1 hP.nodup).1
  have hch : ∀ l ∈ P, ∀ m, l.Perm m → m.IsChain H.Adj := fun l hl m hm =>
    isChain_of_clique (hm.nodup_iff.1 (hnd l hl)) fun u hu v hv =>
      hcl l hl u (hm.mem_iff.2 hu) v (hm.mem_iff.2 hv)
  obtain ⟨R', hR'⟩ := exists_perm_cons_cons hK hK' hne
  have hC' : C ∈ R' := by
    have := hR'.mem_iff.1 hC
    simp only [List.mem_cons] at this
    rcases this with rfl | rfl | h
    · exact absurd rfl hKC
    · exact absurd hKK hKC
    · exact h
  obtain ⟨R, hR⟩ := exists_perm_cons hC'
  have hp : P.Perm ([K, K', C] ++ R) := hR'.trans ((hR.cons K').cons K)
  have hRc : ∀ l ∈ R, l.IsChain H.Adj := fun l hl =>
    hch l (hp.mem_iff.2 (List.mem_append_right _ hl)) l (List.Perm.refl _)
  obtain ⟨K0, h0⟩ := exists_perm_cons hx
  obtain ⟨M, hM⟩ := exists_perm_cons hy
  have l0 := h0.length_eq
  have lM := hM.length_eq
  rw [List.length_cons] at l0 lM
  have hCpos : 0 < C.length := List.length_pos_iff.2 (hP.ne_nil C hC)
  have e' : [K, K', C].flatten = K ++ (K' ++ C) := by simp
  rcases Nat.eq_zero_or_pos K0.length with hz | hpos
  · -- both blocks are single vertices
    obtain rfl := List.length_eq_zero_iff.1 hz
    obtain rfl := List.length_eq_zero_iff.1 (show M.length = 0 by omega)
    obtain rfl := List.perm_singleton.1 h0
    obtain rfl := List.perm_singleton.1 hM
    match C, hC, hKC, hCpos with
    | [c], _, h, _ => exact absurd rfl h
    | c :: d :: D, hC, hKC, _ =>
      have cD : D.IsChain H.Adj := (hch _ hC _ (List.Perm.refl _)).infix ⟨[c, d], [], by simp⟩
      refine hStep_adj_of_regroup F P hP H x y _ [y :: x :: D, [c], [d]] R hp ?_ ?_ hRc ?_
        ⟨_, List.mem_cons_self, Or.inr ⟨[], D, by simp⟩⟩
      · simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil]
        exact (List.perm_append_comm (l₁ := [_]) (l₂ := [_, _]))
      · have e : [y :: x :: D, [c], [d]].flatten = [y] ++ ([x] ++ (D ++ [c, d])) := by simp
        rw [e, e']
        refine List.Perm.trans ?_ (List.perm_append_comm_assoc [y] [x] (c :: d :: D))
        exact ((List.perm_append_comm (l₁ := D) (l₂ := [c, d])).append_left _).append_left _
      · intro l hl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl
        · refine List.isChain_cons_cons.2 ⟨Or.inr (Or.inr ⟨rfl, rfl⟩), ?_⟩
          have : (x :: D).IsChain H.Adj := by
            cases D with
            | nil => simp
            | cons e D =>
              exact List.isChain_cons_cons.2
                ⟨hcr [x] hK _ hC hKC x (by simp) e (by simp), cD⟩
          exact this.imp fun _ _ => Or.inl
        · simp
        · simp
  · -- `z` is the last entry of `K'`
    obtain ⟨M1, z, rfl⟩ : ∃ M1 z, M = M1 ++ [z] :=
      ⟨M.dropLast, M.getLast (List.length_pos_iff.1 (by omega)),
        (List.dropLast_append_getLast _).symm⟩
    have hz : z ∈ K' := hM.mem_iff.2 (by simp)
    rw [List.length_append, List.length_singleton] at lM
    have c0 : K0.IsChain H.Adj := (hch K hK _ h0).infix ⟨[x], [], by simp⟩
    have c1 : (y :: M1).IsChain H.Adj := (hch K' hK' _ hM).infix ⟨[], [z], by simp⟩
    have cC : C.IsChain H.Adj := hch C hC C (List.Perm.refl _)
    have cW : (K0 ++ (C ++ [z])).IsChain H.Adj := by
      refine List.isChain_append.2 ⟨c0, List.isChain_append.2 ⟨cC, by simp, ?_⟩, ?_⟩
      · intro u hu v hv
        have hv' : z = v := by simpa using hv
        subst hv'
        exact hcr C hC K' hK' (by omega) u (List.mem_of_mem_getLast? hu) z hz
      · intro u hu v hv
        rw [List.head?_append_of_ne_nil _ (hP.ne_nil C hC)] at hv
        exact hcr K hK C hC hKC u (h0.mem_iff.2 (by simp [List.mem_of_mem_getLast? hu])) v
          (List.mem_of_mem_head? hv)
    generalize hW : K0 ++ (C ++ [z]) = W at cW
    have lW : W.length = K.length + C.length := by
      rw [← hW]
      simp only [List.length_append, List.length_singleton]
      omega
    refine hStep_adj_of_regroup F P hP H x y _
      [x :: y :: M1, W.take K.length, W.drop K.length] R hp ?_ ?_ hRc ?_
      ⟨_, List.mem_cons_self, Or.inl ⟨[], M1, by simp⟩⟩
    · have e1 : (x :: y :: M1).length = K.length := by
        simp only [List.length_cons]
        omega
      have e2 : (W.take K.length).length = K'.length := by
        rw [List.length_take]
        omega
      have e3 : (W.drop K.length).length = C.length := by
        rw [List.length_drop]
        omega
      simp only [List.map_cons, List.map_nil, e1, e2, e3]
      exact List.Perm.refl _
    · have e : [x :: y :: M1, W.take K.length, W.drop K.length].flatten
          = x :: ((y :: M1) ++ (K0 ++ (C ++ [z]))) := by
        rw [hW]
        simp
      rw [e, e']
      refine List.Perm.trans ?_ (h0.append (hM.append_right C)).symm
      rw [List.cons_append]
      refine List.Perm.cons x ?_
      change ((y :: M1) ++ (K0 ++ (C ++ [z]))).Perm (K0 ++ (y :: (M1 ++ [z]) ++ C))
      refine (List.perm_append_comm_assoc (y :: M1) K0 (C ++ [z])).trans (List.Perm.append_left K0 ?_)
      have : y :: (M1 ++ [z]) ++ C = (y :: M1) ++ ([z] ++ C) := by simp
      rw [this]
      exact List.perm_append_comm.append_left _
    · intro l hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · exact List.isChain_cons_cons.2 ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), c1.imp fun _ _ => Or.inl⟩
      · exact (cW.infix (List.take_prefix _ W).isInfix).imp fun _ _ => Or.inl
      · exact (cW.infix (List.drop_suffix _ W).isInfix).imp fun _ _ => Or.inl

/-- Linear forests with paths of different lengths. If `F` is the disjoint union of the paths listed in
`P`, and two of the lists have different lengths, then the `F`-process on the vertex set of `F` itself,
from any graph `H` that contains `F`, is complete after 4 rounds. -/
theorem lem_forest_unequal {S : Type*} [Fintype S] (F : SimpleGraph S) (P : List (List S))
    (hP : IsPathBlocks F P) (hne : ∃ l ∈ P, ∃ l' ∈ P, l.length ≠ l'.length)
    (H : SimpleGraph S) (hH : F ≤ H) : FMS1.hProcess F H 4 = ⊤ := by
  have h2 : ∀ l ∈ P, ∀ u ∈ l, ∀ v ∈ l, u ≠ v → (FMS1.hProcess F H 2).Adj u v := fun l hl =>
    (lem_forest_blocks F P hP H P (List.Perm.refl _) hP.nodup (hP.isChain hH) l hl).2
  have h3 : ∀ l ∈ P, ∀ l' ∈ P, l.length ≠ l'.length → ∀ u ∈ l, ∀ v ∈ l',
      (FMS1.hProcess F H 3).Adj u v := by
    intro l hl l' hl' h u hu v hv
    rw [hProcess_succ]
    rcases Nat.lt_or_gt_of_ne h with h | h
    · exact unequal_round_two F P hP _ h2 l l' hl hl' h u v hu hv
    · exact (unequal_round_two F P hP _ h2 l' l hl' hl h v u hv hu).symm
  have m23 := hProcess_monotone F H (show 2 ≤ 3 by omega)
  have m34 := hProcess_monotone F H (show 3 ≤ 4 by omega)
  refine top_le_iff.1 fun x y hxy => ?_
  have hxy : x ≠ y := hxy.ne
  obtain ⟨K, hK, hx⟩ := List.mem_flatten.1 (hP.mem x)
  obtain ⟨K', hK', hy⟩ := List.mem_flatten.1 (hP.mem y)
  by_cases e : K = K'
  · subst e
    exact m34 (m23 (h2 K hK x hx y hy hxy))
  by_cases hl : K.length = K'.length
  · obtain ⟨C, hC, hCK⟩ : ∃ C ∈ P, K.length ≠ C.length := by
      obtain ⟨l, h, l', h', hll⟩ := hne
      by_cases e1 : K.length = l.length
      · exact ⟨l', h', fun e2 => hll (e1.symm.trans e2)⟩
      · exact ⟨l, h, e1⟩
    rw [hProcess_succ]
    exact unequal_round_three F P hP _ (fun l hl u hu v hv huv => m23 (h2 l hl u hu v hv huv)) h3
      K K' C hK hK' hC e hl hCK x y hx hy
  · exact m34 (h3 K hK K' hK' hl x hx y hy)

end EveryCaterpillar
