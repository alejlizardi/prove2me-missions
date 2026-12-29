import FMS1.Defs.RunningTime
import EveryCaterpillar.Defs.PathBlocks
import EveryCaterpillar.Support.Process
import EveryCaterpillar.Proofs.LemForestStep

namespace EveryCaterpillar

open SimpleGraph

/-- One list `l` of a copy of the forest is rearranged to `l'`, all other lists are kept: if the
consecutive pairs of `l'` are edges or the pair `xy`, and `xy` is one of them, then `x` and `y` are
adjacent after one round. -/
theorem hStep_adj_of_rearrange {V S : Type*} [Fintype V] (F : SimpleGraph S) (P : List (List S))
    (hP : IsPathBlocks F P) (H : SimpleGraph V) (Q : List (List V))
    (hlen : (Q.map List.length).Perm (P.map List.length)) (hnodup : Q.flatten.Nodup)
    (hchain : ∀ l ∈ Q, l.IsChain H.Adj) (l l' : List V) (hl : l ∈ Q) (hp : l.Perm l') (x y : V)
    (hc : l'.IsChain fun u v => H.Adj u v ∨ (u = x ∧ v = y) ∨ (u = y ∧ v = x))
    (hxy : Consec l' x y) : (FMS1.hStep F H).Adj x y := by
  obtain ⟨Q1, Q2, rfl⟩ := List.append_of_mem hl
  refine lem_forest_step F P hP H x y (Q1 ++ l' :: Q2) ?_ ?_ ?_ ⟨l', by simp, hxy⟩
  · simpa [hp.length_eq] using hlen
  · have h : (Q1 ++ l :: Q2).flatten.Perm (Q1 ++ l' :: Q2).flatten := by
      simp only [List.flatten_append, List.flatten_cons]
      exact (hp.append_right _).append_left _
    exact h.nodup_iff.1 hnodup
  · intro m hm
    rcases List.mem_append.1 hm with h | h
    · exact (hchain m (by simp [h])).imp fun _ _ => Or.inl
    · rcases List.mem_cons.1 h with rfl | h
      · exact hc
      · exact (hchain m (by simp [h])).imp fun _ _ => Or.inl

/-- The first entry of a path that covers one list is adjacent to all others after one round. -/
theorem hStep_adj_head {V S : Type*} [Fintype V] (F : SimpleGraph S) (P : List (List S))
    (hP : IsPathBlocks F P) (H : SimpleGraph V) (Q : List (List V))
    (hlen : (Q.map List.length).Perm (P.map List.length)) (hnodup : Q.flatten.Nodup)
    (hchain : ∀ l ∈ Q, l.IsChain H.Adj) (l : List V) (hl : l ∈ Q) (u : V) (T : List V)
    (hp : l.Perm (u :: T)) (hc : (u :: T).IsChain H.Adj) (v : V) (hv : v ∈ T) :
    (FMS1.hStep F H).Adj u v := by
  obtain ⟨A, C, rfl⟩ := List.append_of_mem hv
  rw [← List.cons_append] at hc hp
  obtain ⟨h1, h2, -⟩ := List.isChain_append.1 hc
  refine hStep_adj_of_rearrange F P hP H Q hlen hnodup hchain l ((u :: A).reverse ++ v :: C) hl
    (hp.trans ((List.reverse_perm _).symm.append_right _)) u v ?_
    (Or.inl ⟨A.reverse, C, by simp⟩)
  refine List.isChain_append.2 ⟨?_, h2.imp fun _ _ => Or.inl, ?_⟩
  · exact List.isChain_reverse.2 (h1.imp fun _ _ h => Or.inl h.symm)
  · simp

/-- If the first entry `p` and the last entry `q` of a list of the copy are adjacent to all others,
then any two inner entries `u`, `v`, in this order, are adjacent after one round. -/
theorem hStep_adj_inner {V S : Type*} [Fintype V] (F : SimpleGraph S) (P : List (List S))
    (hP : IsPathBlocks F P) (H : SimpleGraph V) (Q : List (List V))
    (hlen : (Q.map List.length).Perm (P.map List.length)) (hnodup : Q.flatten.Nodup)
    (hchain : ∀ l ∈ Q, l.IsChain H.Adj) (p q u v : V) (A B C : List V)
    (hl : (p :: A) ++ (u :: B) ++ (v :: C) ++ [q] ∈ Q)
    (h1 : ∀ w ∈ A ++ B ++ [q], H.Adj p w) (h2 : ∀ w ∈ A ++ B ++ C ++ [v], H.Adj q w) :
    (FMS1.hStep F H).Adj u v := by
  have hc := hchain _ hl
  obtain ⟨h3, -, -⟩ := List.isChain_append.1 hc
  obtain ⟨h4, hvC, -⟩ := List.isChain_append.1 h3
  obtain ⟨hpA, huB, -⟩ := List.isChain_append.1 h4
  have hA : A.IsChain H.Adj := hpA.tail
  have hB : B.IsChain H.Adj := huB.tail
  -- the new order: A, p, B, q, C reversed, v, u
  refine hStep_adj_of_rearrange F P hP H Q hlen hnodup hchain _
    (A ++ (p :: (B ++ (q :: ((v :: C).reverse ++ [u]))))) hl ?_ u v ?_
    (Or.inr ⟨A ++ (p :: (B ++ (q :: C.reverse))), [], by simp⟩)
  · classical
    rw [List.perm_iff_count]
    intro a
    simp only [List.count_append, List.count_cons, List.count_reverse, List.count_nil]
    omega
  · have e1 : ((v :: C).reverse ++ [u]).IsChain
        fun a b => H.Adj a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
      refine List.isChain_append.2 ⟨List.isChain_reverse.2 (hvC.imp fun _ _ h => Or.inl h.symm),
        by simp, by simp⟩
    have e2 : (q :: ((v :: C).reverse ++ [u])).IsChain
        fun a b => H.Adj a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
      refine List.isChain_cons.2 ⟨fun w hw => Or.inl (h2 w ?_), e1⟩
      rw [List.head?_append_of_ne_nil _ (by simp)] at hw
      have := List.mem_of_mem_head? hw
      simp only [List.mem_reverse, List.mem_cons] at this
      simp only [List.mem_append, List.mem_singleton]
      tauto
    have e3 : (B ++ (q :: ((v :: C).reverse ++ [u]))).IsChain
        fun a b => H.Adj a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
      refine List.isChain_append.2 ⟨hB.imp fun _ _ => Or.inl, e2, fun a ha b hb => ?_⟩
      obtain rfl : q = b := by simpa using hb
      exact Or.inl (h2 a (by simp [List.mem_of_mem_getLast? ha])).symm
    refine List.isChain_append.2 ⟨hA.imp fun _ _ => Or.inl,
      List.isChain_cons.2 ⟨fun w hw => Or.inl (h1 w ?_), e3⟩, fun a ha b hb => ?_⟩
    · cases B with
      | nil => simp_all
      | cons b B => simp_all
    · obtain rfl : p = b := by simpa using hb
      exact Or.inl (h1 a (by simp [List.mem_of_mem_getLast? ha])).symm

/-- Two rounds fill the paths of a linear forest. Let `F` be the disjoint union of the paths listed in
`P`, and let `Q` be the vertex lists of a copy of `F` in `H`: lists without repetition, of the same
lengths as those of `P`, with consecutive entries adjacent in `H`. For a list `l` of `Q`:

* after one round the first and the last entry of `l` are adjacent to all other entries of `l`;
* after two rounds any two entries of `l` are adjacent. -/
theorem lem_forest_blocks {V S : Type*} [Fintype V] (F : SimpleGraph S) (P : List (List S))
    (hP : IsPathBlocks F P) (H : SimpleGraph V) (Q : List (List V))
    (hlen : (Q.map List.length).Perm (P.map List.length)) (hnodup : Q.flatten.Nodup)
    (hchain : ∀ l ∈ Q, l.IsChain H.Adj) (l : List V) (hl : l ∈ Q) :
    (∀ u ∈ l, ∀ v ∈ l, u ≠ v → (l.head? = some u ∨ l.getLast? = some u) →
      (FMS1.hProcess F H 1).Adj u v) ∧
    ∀ u ∈ l, ∀ v ∈ l, u ≠ v → (FMS1.hProcess F H 2).Adj u v := by
  have hfirst : ∀ u ∈ l, ∀ v ∈ l, u ≠ v → (l.head? = some u ∨ l.getLast? = some u) →
      (FMS1.hProcess F H 1).Adj u v := by
    intro u _ v hv huv h
    rw [hProcess_succ]
    show (FMS1.hStep F H).Adj u v
    rcases h with h | h
    · obtain ⟨T, rfl⟩ := List.head?_eq_some_iff.1 h
      exact hStep_adj_head F P hP H Q hlen hnodup hchain _ hl u T (.refl _) (hchain _ hl) v
        ((List.mem_cons.1 hv).resolve_left huv.symm)
    · obtain ⟨T, rfl⟩ := List.getLast?_eq_some_iff.1 h
      have hr : (T ++ [u]).reverse = u :: T.reverse := by simp
      refine hStep_adj_head F P hP H Q hlen hnodup hchain _ hl u T.reverse
        (hr ▸ (List.reverse_perm _).symm) ?_ v ?_
      · rw [← hr]
        exact List.isChain_reverse.2 ((hchain _ hl).imp fun _ _ h => h.symm)
      · simpa [huv.symm] using hv
  refine ⟨hfirst, ?_⟩
  have hup : ∀ {a b}, (FMS1.hProcess F H 1).Adj a b → (FMS1.hProcess F H 2).Adj a b :=
    fun h => hProcess_monotone F H (by norm_num : 1 ≤ 2) h
  have hchain1 : ∀ m ∈ Q, m.IsChain (FMS1.hProcess F H 1).Adj := fun m hm =>
    (hchain m hm).imp fun _ _ h => hProcess_monotone F H (Nat.zero_le 1) h
  have hln : l.Nodup := (List.nodup_flatten.1 hnodup).1 l hl
  -- `u` before `v`
  have key : ∀ u v (A B C : List V), l = A ++ u :: (B ++ v :: C) →
      (FMS1.hProcess F H 2).Adj u v := by
    intro u v A B C h
    have huv : u ≠ v := by
      rintro rfl
      rw [h] at hln
      simp [List.nodup_append] at hln
    have hu : u ∈ l := by simp [h]
    have hv : v ∈ l := by simp [h]
    rcases A with _ | ⟨p, A⟩
    · exact hup (hfirst u hu v hv huv (Or.inl (by simp [h])))
    rcases List.eq_nil_or_concat C with rfl | ⟨C, q, rfl⟩
    · exact hup (hfirst v hv u hu huv.symm (Or.inr
        (List.getLast?_eq_some_iff.2 ⟨p :: A ++ u :: B, by simp [h]⟩))).symm
    have h' : l = (p :: A) ++ (u :: B) ++ (v :: C) ++ [q] := by simp [h]
    subst h'
    rw [hProcess_succ]
    refine hStep_adj_inner F P hP _ Q hlen hnodup hchain1 p q u v A B C hl ?_ ?_
    · intro w hw
      refine hfirst p (by simp) w ?_ ?_ (Or.inl (by simp))
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil] at hw ⊢
        tauto
      · rintro rfl
        clear h hfirst hchain hchain1 hl hnodup hlen
        simp only [List.mem_append, List.mem_singleton] at hw
        simp only [List.cons_append, List.nodup_cons, List.mem_append, List.mem_cons] at hln
        tauto
    · intro w hw
      refine hfirst q (by simp) w ?_ ?_ (Or.inr (List.getLast?_eq_some_iff.2 ⟨_, rfl⟩))
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil] at hw ⊢
        tauto
      · rintro rfl
        clear h hfirst hchain hchain1 hl hnodup hlen
        have := (List.nodup_append.1 hln).2.2
        simp only [List.mem_append, List.mem_singleton] at hw
        refine this q ?_ q (by simp) rfl
        simp only [List.mem_append, List.mem_cons]
        tauto
  intro u hu v hv huv
  obtain ⟨A, C, h⟩ := List.append_of_mem hu
  have hv' : v ∈ A ∨ v ∈ C := by
    rw [h] at hv
    simpa [huv.symm] using hv
  rcases hv' with hv' | hv'
  · obtain ⟨A1, A2, rfl⟩ := List.append_of_mem hv'
    exact (key v u A1 A2 C (by simp [h])).symm
  · obtain ⟨C1, C2, rfl⟩ := List.append_of_mem hv'
    exact key u v A C1 C2 h

end EveryCaterpillar
