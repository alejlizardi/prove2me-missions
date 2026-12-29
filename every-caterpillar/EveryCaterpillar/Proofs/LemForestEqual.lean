import FMS1.Defs.RunningTime
import EveryCaterpillar.Defs.PathBlocks
import EveryCaterpillar.Support.Process
import EveryCaterpillar.Support.ForestLists
import EveryCaterpillar.Proofs.LemForestStep
import EveryCaterpillar.Proofs.LemForestBlocks

namespace EveryCaterpillar

open SimpleGraph

/-- The vertex set is partitioned into the lists of `C`; each list is a clique of `H`, and its length is
a multiple of `a`. -/
structure IsCliqueParts {S : Type*} (H : SimpleGraph S) (a : ℕ) (C : List (List S)) : Prop where
  nodup : C.flatten.Nodup
  mem : ∀ v, v ∈ C.flatten
  dvd : ∀ l ∈ C, a ∣ l.length
  clique : ∀ l ∈ C, ∀ u ∈ l, ∀ v ∈ l, u ≠ v → H.Adj u v

theorem IsCliqueParts.mono {S : Type*} {H H' : SimpleGraph S} {a : ℕ} {C : List (List S)}
    (h : IsCliqueParts H a C) (hH : H ≤ H') : IsCliqueParts H' a C :=
  ⟨h.nodup, h.mem, h.dvd, fun l hl u hu v hv huv => hH (h.clique l hl u hu v hv huv)⟩

theorem IsCliqueParts.perm {S : Type*} {H : SimpleGraph S} {a : ℕ} {C C' : List (List S)}
    (h : IsCliqueParts H a C) (hp : C.Perm C') : IsCliqueParts H a C' :=
  ⟨hp.flatten.nodup_iff.1 h.nodup, fun v => hp.flatten.mem_iff.1 (h.mem v),
    fun l hl => h.dvd l (hp.mem_iff.2 hl), fun l hl => h.clique l (hp.mem_iff.2 hl)⟩

/-- One round for paths of equal length `a`: the pair `xy` starts one sequence of length `a`, and all
other vertices are arranged in chains whose lengths are multiples of `a`. -/
theorem hStep_adj_of_cut {S : Type*} [Fintype S] (F : SimpleGraph S) (P : List (List S))
    (hP : IsPathBlocks F P) (a : ℕ) (ha : 0 < a) (hlen : ∀ l ∈ P, l.length = a)
    (H : SimpleGraph S) (x y : S) (T : List S) (L : List (List S))
    (hT : (x :: y :: T).length = a) (hTc : (y :: T).IsChain H.Adj)
    (hL : ∀ l ∈ L, a ∣ l.length ∧ l.IsChain H.Adj)
    (hp : ((x :: y :: T) ++ L.flatten).Perm P.flatten) : (FMS1.hStep F H).Adj x y := by
  obtain ⟨Q, h1, h2⟩ := exists_cut_all a L hL
  have hQ : ∀ l ∈ (x :: y :: T) :: Q, l.length = a := by
    intro l hl
    rcases List.mem_cons.1 hl with rfl | hl
    · exact hT
    · exact (h2 l hl).1
  have hf : ((x :: y :: T) :: Q).flatten.Perm P.flatten := by
    rw [List.flatten_cons, h1]
    exact hp
  have e1 : ((x :: y :: T) :: Q).map List.length = List.replicate (Q.length + 1) a :=
    List.eq_replicate_iff.2 ⟨by simp, by
      intro b hb
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hb
      exact hQ l hl⟩
  have e2 : P.map List.length = List.replicate P.length a :=
    List.eq_replicate_iff.2 ⟨by simp, by
      intro b hb
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hb
      exact hlen l hl⟩
  have e3 : Q.length + 1 = P.length := by
    have h5 := hf.length_eq
    rw [List.length_flatten, List.length_flatten, e1, e2, List.sum_replicate,
      List.sum_replicate, smul_eq_mul, smul_eq_mul] at h5
    exact Nat.eq_of_mul_eq_mul_right ha h5
  refine lem_forest_step F P hP H x y ((x :: y :: T) :: Q) (by rw [e1, e2, e3])
    (hf.nodup_iff.2 hP.nodup) ?_ ⟨_, List.mem_cons_self, Or.inl ⟨[], T, by simp⟩⟩
  intro l hl
  rcases List.mem_cons.1 hl with rfl | hl
  · exact List.isChain_cons_cons.2 ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), hTc.imp fun _ _ => Or.inl⟩
  · exact (h2 l hl).2.imp fun _ _ => Or.inl

/-- (d1) of L8(d): an edge `x'y'` between the cliques `K` and `K'` gives all pairs `xy` between them with
`x ≠ x'` and `y ≠ y'` one round later. -/
theorem hStep_adj_of_cross {S : Type*} [Fintype S] (F : SimpleGraph S) (P : List (List S))
    (hP : IsPathBlocks F P) (a : ℕ) (ha : 3 ≤ a) (hlen : ∀ l ∈ P, l.length = a)
    (H : SimpleGraph S) (K K' : List S) (R : List (List S))
    (hC : IsCliqueParts H a (K :: K' :: R)) (x' y' x y : S) (hx' : x' ∈ K) (hy' : y' ∈ K')
    (hx : x ∈ K) (hy : y ∈ K') (hxx : x ≠ x') (hyy : y ≠ y') (h : H.Adj x' y') :
    (FMS1.hStep F H).Adj x y := by
  have hnd : ∀ l ∈ K :: K' :: R, l.Nodup := (List.nodup_flatten.1 hC.nodup).1
  have hch : ∀ l ∈ K :: K' :: R, ∀ m, l.Perm m → m.IsChain H.Adj := fun l hl m hm =>
    isChain_of_clique (hm.nodup_iff.1 (hnd l hl)) fun u hu v hv =>
      hC.clique l hl u (hm.mem_iff.2 hu) v (hm.mem_iff.2 hv)
  obtain ⟨K0, h0⟩ := exists_perm_cons_cons hx hx' hxx
  obtain ⟨N, hN⟩ := exists_perm_cons_cons hy hy' hyy
  have l0 := h0.length_eq
  have lN := hN.length_eq
  simp only [List.length_cons] at l0 lN
  obtain ⟨p, hp⟩ := hC.dvd K (by simp)
  obtain ⟨q, hq⟩ := hC.dvd K' (by simp)
  have hqa : a ≤ K'.length := Nat.le_of_dvd (by omega) ⟨q, hq⟩
  -- `N` is divided into `T` (for the first sequence) and `N'`
  obtain ⟨T, N', rfl, hT⟩ : ∃ T N', N = T ++ N' ∧ T.length + 2 = a :=
    ⟨N.take (a - 2), N.drop (a - 2), (List.take_append_drop _ _).symm, by
      rw [List.length_take]
      omega⟩
  rw [List.length_append] at lN
  have p1 : K'.Perm ((y :: T) ++ (y' :: N')) := by
    refine hN.trans ?_
    rw [List.cons_append]
    exact (List.perm_middle.symm).cons y
  have c1 := hch K' (by simp) _ p1
  have p2 : K.Perm ([x] ++ (K0 ++ [x'])) :=
    h0.trans ((List.perm_append_singleton x' K0).symm.cons x)
  have c2 := hch K (by simp) _ p2
  refine hStep_adj_of_cut F P hP a (by omega) hlen H x y T ((K0 ++ x' :: y' :: N') :: R)
    (by simp only [List.length_cons]; omega) (c1.infix ⟨[], y' :: N', by simp⟩) ?_ ?_
  · intro l hl
    rcases List.mem_cons.1 hl with rfl | hl
    · refine ⟨?_, isChain_join (c2.infix ⟨[x], [], by simp⟩) h (c1.infix ⟨y :: T, [], by simp⟩)⟩
      have e : (K0 ++ x' :: y' :: N').length + a = K.length + K'.length := by
        simp only [List.length_append, List.length_cons]
        omega
      refine (Nat.dvd_add_left (Nat.dvd_refl a)).1 ?_
      rw [e]
      exact Nat.dvd_add ⟨p, hp⟩ ⟨q, hq⟩
    · exact ⟨hC.dvd l (by simp [hl]), hch l (by simp [hl]) l (List.Perm.refl _)⟩
  · have h1 : (K :: K' :: R).flatten.Perm P.flatten :=
      (List.perm_ext_iff_of_nodup hC.nodup hP.nodup).2 fun v => by simp only [hC.mem v, hP.mem v]
    refine List.Perm.trans ?_ h1
    have e1 : (x :: y :: T) ++ ((K0 ++ x' :: y' :: N') :: R).flatten
        = [x] ++ ((y :: T) ++ ((K0 ++ [x']) ++ ((y' :: N') ++ R.flatten))) := by simp
    have e2 : (K :: K' :: R).flatten = K ++ (K' ++ R.flatten) := by simp
    rw [e1, e2]
    refine List.Perm.trans ?_ (p2.append (p1.append_right _)).symm
    rw [List.append_assoc [x], List.append_assoc (y :: T)]
    exact (List.perm_append_comm_assoc _ _ _).append_left _

/-- The merging step of L8(d): an edge between two cliques of the partition makes them one clique two
rounds later. -/
theorem IsCliqueParts.merge {S : Type*} [Fintype S] (F : SimpleGraph S) (P : List (List S))
    (hP : IsPathBlocks F P) (a : ℕ) (ha : 3 ≤ a) (hlen : ∀ l ∈ P, l.length = a)
    (H : SimpleGraph S) (K K' : List S) (R : List (List S))
    (hC : IsCliqueParts H a (K :: K' :: R)) (x' y' : S) (hx' : x' ∈ K) (hy' : y' ∈ K')
    (h : H.Adj x' y') :
    IsCliqueParts (FMS1.hStep F (FMS1.hStep F H)) a ((K ++ K') :: R) := by
  have s1 := le_hStep F H
  have s2 := le_hStep F (FMS1.hStep F H)
  have hC1 := hC.mono s1
  have hC2 := hC1.mono s2
  -- a third vertex in each of the two lists
  have third : ∀ l ∈ K :: K' :: R, ∀ u v : S, u ∈ l → ∃ w ∈ l, w ≠ u ∧ w ≠ v := by
    intro l hl u v hu
    have hn : l.Nodup := (List.nodup_flatten.1 hC.nodup).1 l hl
    have h3 : 3 ≤ l.length :=
      ha.trans (Nat.le_of_dvd (List.length_pos_of_mem hu) (hC.dvd l hl))
    by_contra hno
    push Not at hno
    have hsub : l ⊆ [u, v] := by
      intro w hw
      by_cases e : w = u
      · simp [e]
      · simp [hno w hw e]
    have := (hn.subperm hsub).length_le
    simp only [List.length_cons, List.length_nil] at this
    omega
  have d1 : ∀ x ∈ K, ∀ y ∈ K', x ≠ x' → y ≠ y' → (FMS1.hStep F H).Adj x y :=
    fun x hx y hy hxx hyy =>
      hStep_adj_of_cross F P hP a ha hlen H K K' R hC x' y' x y hx' hy' hx hy hxx hyy h
  have cross : ∀ x ∈ K, ∀ y ∈ K', (FMS1.hStep F (FMS1.hStep F H)).Adj x y := by
    intro x hx y hy
    by_cases e1 : x = x'
    · by_cases e2 : y = y'
      · rw [e1, e2]
        exact s2 (s1 h)
      · obtain ⟨x2, hx2, n1, -⟩ := third K (by simp) x' x' hx'
        obtain ⟨y2, hy2, n2, n3⟩ := third K' (by simp) y y' hy
        exact hStep_adj_of_cross F P hP a ha hlen _ K K' R hC1 x2 y2 x y hx2 hy2 hx hy
          (by rw [e1]; exact n1.symm) n2.symm (d1 x2 hx2 y2 hy2 n1 n3)
    · by_cases e2 : y = y'
      · obtain ⟨x2, hx2, n1, n2⟩ := third K (by simp) x x' hx
        obtain ⟨y2, hy2, n3, -⟩ := third K' (by simp) y' y' hy'
        exact hStep_adj_of_cross F P hP a ha hlen _ K K' R hC1 x2 y2 x y hx2 hy2 hx hy
          n1.symm (by rw [e2]; exact n3.symm) (d1 x2 hx2 y2 hy2 n2 n3)
      · exact s2 (d1 x hx y hy e1 e2)
  have e : ((K ++ K') :: R).flatten = (K :: K' :: R).flatten := by simp
  refine ⟨by rw [e]; exact hC.nodup, by rw [e]; exact hC.mem, ?_, ?_⟩
  · intro l hl
    rcases List.mem_cons.1 hl with rfl | hl
    · rw [List.length_append]
      exact Nat.dvd_add (hC.dvd K (by simp)) (hC.dvd K' (by simp))
    · exact hC.dvd l (by simp [hl])
  · intro l hl u hu v hv huv
    rcases List.mem_cons.1 hl with rfl | hl
    · rcases List.mem_append.1 hu with hu | hu <;> rcases List.mem_append.1 hv with hv | hv
      · exact hC2.clique K (by simp) u hu v hv huv
      · exact cross u hu v hv
      · exact (cross v hv u hu).symm
      · exact hC2.clique K' (by simp) u hu v hv huv
    · exact hC2.clique l (by simp [hl]) u hu v hv huv

/-- Claim D of L8(d): if after `j` rounds the vertex set is partitioned into `n + 1` cliques whose sizes
are multiples of `a`, the process stops within `j + 3n` rounds. -/
theorem runningTime_le_of_cliqueParts {S : Type*} [Fintype S] (F : SimpleGraph S)
    (P : List (List S)) (hP : IsPathBlocks F P) (a : ℕ) (ha : 3 ≤ a)
    (hlen : ∀ l ∈ P, l.length = a) (H : SimpleGraph S) : ∀ (n j : ℕ) (C : List (List S)),
    C.length = n + 1 → IsCliqueParts (FMS1.hProcess F H j) a C →
      FMS1.runningTime F H ≤ j + 3 * n := by
  intro n
  induction n with
  | zero =>
    intro j C hn hC
    obtain ⟨K, rfl⟩ := List.length_eq_one_iff.1 hn
    refine runningTime_le_of_eq_top (top_le_iff.1 fun x y hxy => ?_)
    exact hC.clique K (by simp) x (by simpa using hC.mem x) y (by simpa using hC.mem y) hxy.ne
  | succ n ih =>
    intro j C hn hC
    by_cases hj : FMS1.runningTime F H ≤ j
    · omega
    obtain ⟨x, y, h1, h2⟩ := exists_new_adj (not_le.1 hj)
    obtain ⟨K, hK, hx⟩ := List.mem_flatten.1 (hC.mem x)
    obtain ⟨K', hK', hy⟩ := List.mem_flatten.1 (hC.mem y)
    have hne : K ≠ K' := by
      rintro rfl
      exact h1 (hC.clique K hK x hx y hy h2.ne)
    obtain ⟨R, hR⟩ := exists_perm_cons_cons hK hK' hne
    have hl := hR.length_eq
    simp only [List.length_cons] at hl
    have key := IsCliqueParts.merge F P hP a ha hlen (FMS1.hStep F (FMS1.hProcess F H j)) K K' R
      ((hC.perm hR).mono (le_hStep F _)) x y hx hy h2
    rw [← hProcess_succ, ← hProcess_succ, ← hProcess_succ] at key
    have := ih (j + 1 + 1 + 1) _ (by simp only [List.length_cons]; omega) key
    omega

/-- Linear forests of `c` paths on `a ≥ 3` vertices each. The process of such a graph `F` on the vertex set
of `F` itself, from any graph `H` that contains `F`, stops within `3c - 1` rounds. -/
theorem lem_forest_equal {S : Type*} [Fintype S] (F : SimpleGraph S) (P : List (List S))
    (hP : IsPathBlocks F P) (hne : P ≠ []) (a : ℕ) (ha : 3 ≤ a)
    (hlen : ∀ l ∈ P, l.length = a) (H : SimpleGraph S) (hH : F ≤ H) :
    FMS1.runningTime F H + 1 ≤ 3 * P.length := by
  have hpos := List.length_pos_iff.2 hne
  have h := runningTime_le_of_cliqueParts F P hP a ha hlen H (P.length - 1) 2 P (by omega)
    ⟨hP.nodup, hP.mem, fun l hl => by rw [hlen l hl], fun l hl =>
      (lem_forest_blocks F P hP H P (List.Perm.refl _) hP.nodup (hP.isChain hH) l hl).2⟩
  omega

end EveryCaterpillar
