import FMS1.Defs.RunningTime
import EveryCaterpillar.Defs.PathBlocks
import EveryCaterpillar.Support.Process
import EveryCaterpillar.Proofs.LemForestStep
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Basic

namespace EveryCaterpillar

open SimpleGraph

/-- `m` is a perfect matching of all of `S`, given as a map: every vertex is sent to its partner. -/
def IsMatch {S : Type*} (m : S → S) : Prop :=
  (∀ w, m (m w) = w) ∧ ∀ w, m w ≠ w

/-- The pairs of a perfect matching, on a set `A` closed under it, can be listed. -/
theorem exists_pair_list {S : Type*} [DecidableEq S] {m : S → S} (hm : IsMatch m) :
    ∀ (n : ℕ) (A : Finset S), A.card = n → (∀ w ∈ A, m w ∈ A) →
      ∃ Q : List (List S), Q.flatten.Nodup ∧ (∀ w, w ∈ Q.flatten ↔ w ∈ A) ∧
        ∀ l ∈ Q, ∃ w, l = [w, m w] := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A hA hcl
    rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · exact ⟨[], by simp, by simp, by simp⟩
    · have hma := hcl a ha
      have hlt : ((A.erase a).erase (m a)).card < n := by
        rw [← hA]
        exact (Finset.card_le_card (Finset.erase_subset _ _)).trans_lt
          (Finset.card_erase_lt_of_mem ha)
      obtain ⟨Q, h1, h2, h3⟩ := ih _ hlt ((A.erase a).erase (m a)) rfl (by
        intro w hw
        simp only [Finset.mem_erase] at hw ⊢
        refine ⟨fun h => hw.2.1 ?_, fun h => hw.1 ?_, hcl w hw.2.2⟩
        · rw [← hm.1 w, h, hm.1]
        · rw [← h, hm.1])
      refine ⟨[a, m a] :: Q, ?_, ?_, ?_⟩
      · have := hm.2 a
        simp [h1, h2, this.symm]
      · intro w
        simp only [List.flatten_cons, List.mem_append, List.mem_cons, List.not_mem_nil, h2,
          Finset.mem_erase]
        by_cases e1 : w = a
        · simp [e1, ha]
        · by_cases e2 : w = m a
          · simp [e2, hma]
          · simp [e1, e2]
      · intro l hl
        rcases List.mem_cons.1 hl with rfl | hl
        · exact ⟨a, rfl⟩
        · exact h3 l hl

/-- One round for a perfect matching `F`: if some perfect matching of the vertex set contains the pair
`x`, `m x` and all its other pairs are edges of `H`, then `x` and `m x` are adjacent after one round. -/
theorem hStep_adj_of_match {S : Type*} [Fintype S] (F : SimpleGraph S) (P : List (List S))
    (hP : IsPathBlocks F P) (hlen : ∀ l ∈ P, l.length = 2) (H : SimpleGraph S)
    {m : S → S} (hm : IsMatch m) (x : S)
    (h : ∀ w, w ≠ x → w ≠ m x → H.Adj w (m w)) : (FMS1.hStep F H).Adj x (m x) := by
  classical
  obtain ⟨Q, h1, h2, h3⟩ := exists_pair_list hm _ Finset.univ rfl (by simp)
  have hQ2 : ∀ l ∈ Q, l.length = 2 := by
    intro l hl
    obtain ⟨w, rfl⟩ := h3 l hl
    rfl
  have e1 : Q.map List.length = List.replicate Q.length 2 :=
    List.eq_replicate_iff.2 ⟨by simp, by simpa using hQ2⟩
  have e2 : P.map List.length = List.replicate P.length 2 :=
    List.eq_replicate_iff.2 ⟨by simp, by simpa using hlen⟩
  have e3 : Q.length = P.length := by
    have h4 : Q.flatten.Perm P.flatten :=
      (List.perm_ext_iff_of_nodup h1 hP.nodup).2 fun w => by simp [h2, hP.mem w]
    have h5 := h4.length_eq
    rw [List.length_flatten, List.length_flatten, e1, e2, List.sum_replicate,
      List.sum_replicate, smul_eq_mul, smul_eq_mul] at h5
    omega
  refine lem_forest_step F P hP H x (m x) Q (by rw [e1, e2, e3]) h1 ?_ ?_
  · intro l hl
    obtain ⟨w, rfl⟩ := h3 l hl
    simp only [List.isChain_cons_cons, List.IsChain.singleton, and_true]
    by_cases hw : w = x
    · exact Or.inr (Or.inl ⟨hw, by rw [hw]⟩)
    · by_cases hw' : w = m x
      · exact Or.inr (Or.inr ⟨hw', by rw [hw', hm.1]⟩)
      · exact Or.inl (h w hw hw')
  · obtain ⟨l, hl, hx⟩ := List.mem_flatten.1 ((h2 x).2 (Finset.mem_univ x))
    obtain ⟨w, rfl⟩ := h3 l hl
    refine ⟨_, hl, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact Or.inl ⟨[], [], by simp⟩
    · rw [hm.1]
      exact Or.inr ⟨[], [], by simp⟩

/-- The matching `m` with the names of `a` and `b` exchanged. -/
def conj {S : Type*} [DecidableEq S] (m : S → S) (a b : S) (w : S) : S :=
  Equiv.swap a b (m (Equiv.swap a b w))

theorem IsMatch.conj {S : Type*} [DecidableEq S] {m : S → S} (hm : IsMatch m) (a b : S) :
    IsMatch (conj m a b) := by
  refine ⟨fun w => by simp [EveryCaterpillar.conj, hm.1], fun w h => hm.2 (Equiv.swap a b w) ?_⟩
  have := congrArg (Equiv.swap a b) h
  simpa [EveryCaterpillar.conj] using this

/-- Switching: a perfect matching of `H` contains the pairs `p`, `m p` and `r`, `m r`. If `pr` is an
edge, then `m p` and `m r` are adjacent after one round. -/
theorem hStep_adj_of_switch {S : Type*} [Fintype S] (F : SimpleGraph S) (P : List (List S))
    (hP : IsPathBlocks F P) (hlen : ∀ l ∈ P, l.length = 2) (H : SimpleGraph S)
    {m : S → S} (hm : IsMatch m) (hH : ∀ w, H.Adj w (m w)) {p r : S} (hpr : H.Adj p r)
    (hne : r ≠ m p) : (FMS1.hStep F H).Adj (m p) (m r) := by
  classical
  have hp := hm.2 p
  have hr := hm.2 r
  have h1 : m r ≠ p := fun h => hne (by rw [← h, hm.1])
  have h2 : m r ≠ m p := fun h => hpr.ne (by rw [← hm.1 p, ← h, hm.1])
  -- the new matching: exchange `m p` and `r`
  have c1 : conj m (m p) r (m p) = m r := by
    rw [conj, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h2 hr]
  have key := hStep_adj_of_match F P hP hlen H (hm.conj (m p) r) (m p) ?_
  · rwa [c1] at key
  · rw [c1]
    intro w w1 w2
    by_cases e1 : w = r
    · subst e1
      rw [conj, Equiv.swap_apply_right, hm.1, Equiv.swap_apply_of_ne_of_ne hp.symm hpr.ne]
      exact hpr.symm
    · rw [conj, Equiv.swap_apply_of_ne_of_ne w1 e1]
      by_cases e2 : w = p
      · subst e2
        rw [Equiv.swap_apply_left]
        exact hpr
      · rw [Equiv.swap_apply_of_ne_of_ne]
        · exact hH w
        · exact fun h => e2 (by rw [← hm.1 w, h, hm.1])
        · exact fun h => w2 (by rw [← h, hm.1])

/-- The vertex set is partitioned into classes (the values of `κ`), each with two sides (the values of
`σ`) that are matched by `m`. All pairs between the two sides of a class are edges, and a class not
listed in `B` is a clique. -/
structure IsSplit {S ι : Type*} (H : SimpleGraph S) (m : S → S) (κ : S → ι) (σ : S → Bool)
    (B : Finset ι) : Prop where
  isMatch : IsMatch m
  cls : ∀ w, κ (m w) = κ w
  side : ∀ w, σ (m w) = !σ w
  cross : ∀ u v, κ u = κ v → σ u ≠ σ v → H.Adj u v
  full : ∀ u v, κ u = κ v → u ≠ v → κ u ∉ B → H.Adj u v

theorem IsSplit.adj {S ι : Type*} {H : SimpleGraph S} {m : S → S} {κ : S → ι} {σ : S → Bool}
    {B : Finset ι} (h : IsSplit H m κ σ B) (w : S) : H.Adj w (m w) :=
  h.cross _ _ (h.cls w).symm (by rw [h.side]; cases σ w <;> simp)

theorem IsSplit.mono {S ι : Type*} {H H' : SimpleGraph S} {m : S → S} {κ : S → ι} {σ : S → Bool}
    {B : Finset ι} (h : IsSplit H m κ σ B) (hH : H ≤ H') : IsSplit H' m κ σ B :=
  ⟨h.isMatch, h.cls, h.side, fun u v h1 h2 => hH (h.cross u v h1 h2),
    fun u v h1 h2 h3 => hH (h.full u v h1 h2 h3)⟩

/-- Exchanging two vertices on the same side of the same class keeps the partition. -/
theorem IsSplit.conj {S ι : Type*} [DecidableEq S] {H : SimpleGraph S} {m : S → S} {κ : S → ι}
    {σ : S → Bool} {B : Finset ι} (h : IsSplit H m κ σ B) {a b : S} (h1 : κ a = κ b)
    (h2 : σ a = σ b) : IsSplit H (conj m a b) κ σ B := by
  have e1 : ∀ w, κ (Equiv.swap a b w) = κ w := by
    intro w
    rw [Equiv.swap_apply_def]
    split_ifs with h3 h4
    · rw [h3, h1]
    · rw [h4, h1]
    · rfl
  have e2 : ∀ w, σ (Equiv.swap a b w) = σ w := by
    intro w
    rw [Equiv.swap_apply_def]
    split_ifs with h3 h4
    · rw [h3, h2]
    · rw [h4, h2]
    · rfl
  exact ⟨h.isMatch.conj a b, fun w => by rw [EveryCaterpillar.conj, e1, h.cls, e1],
    fun w => by rw [EveryCaterpillar.conj, e2, h.side, e2], h.cross, h.full⟩

/-- The matching can be chosen to contain two given disjoint pairs, each between the two sides of a
class. -/
theorem IsSplit.exists_match {S ι : Type*} {H : SimpleGraph S} {m : S → S} {κ : S → ι}
    {σ : S → Bool} {B : Finset ι} (h : IsSplit H m κ σ B) {p q r t : S}
    (hpq : κ p = κ q) (hpq' : σ p ≠ σ q) (hrt : κ r = κ t) (hrt' : σ r ≠ σ t)
    (h1 : p ≠ r) (h2 : p ≠ t) (h3 : q ≠ r) (h4 : q ≠ t) :
    ∃ m', IsSplit H m' κ σ B ∧ m' p = q ∧ m' r = t := by
  classical
  have hb : ∀ {a b : Bool}, a ≠ b → (!a) = b := by decide
  have s1 : IsSplit H (EveryCaterpillar.conj m (m p) q) κ σ B :=
    h.conj (by rw [h.cls, hpq]) (by rw [h.side, hb hpq'])
  have e1 : EveryCaterpillar.conj m (m p) q p = q := by
    rw [EveryCaterpillar.conj, Equiv.swap_apply_of_ne_of_ne (h.isMatch.2 p).symm
      (fun e => hpq' (by rw [← e])), Equiv.swap_apply_left]
  generalize EveryCaterpillar.conj m (m p) q = n at s1 e1
  refine ⟨EveryCaterpillar.conj n (n r) t,
    s1.conj (by rw [s1.cls, hrt]) (by rw [s1.side, hb hrt']), ?_, ?_⟩
  · have a1 : p ≠ n r := fun e => h3 (by rw [← e1, e, s1.isMatch.1])
    have a2 : q ≠ n r := fun e => h1 (by rw [← s1.isMatch.1 p, e1, e, s1.isMatch.1])
    rw [EveryCaterpillar.conj, Equiv.swap_apply_of_ne_of_ne a1 h2, e1,
      Equiv.swap_apply_of_ne_of_ne a2 h4]
  · rw [EveryCaterpillar.conj, Equiv.swap_apply_of_ne_of_ne (s1.isMatch.2 r).symm
      (fun e => hrt' (by rw [← e])), Equiv.swap_apply_left]

/-- An edge between two sides that are not the two sides of one class gives, after one round, all pairs
between the opposite sides. -/
theorem IsSplit.spread {S ι : Type*} [Fintype S] (F : SimpleGraph S) (P : List (List S))
    (hP : IsPathBlocks F P) (hlen : ∀ l ∈ P, l.length = 2) {H : SimpleGraph S} {m : S → S}
    {κ : S → ι} {σ : S → Bool} {B : Finset ι} (h : IsSplit H m κ σ B) {x' y' : S}
    (hxy : H.Adj x' y') (hno : κ x' = κ y' → σ x' = σ y') {x y : S} (hx : κ x = κ x')
    (hx' : σ x ≠ σ x') (hy : κ y = κ y') (hy' : σ y ≠ σ y') (hne : x ≠ y) :
    (FMS1.hStep F H).Adj x y := by
  have a1 : x' ≠ y := by
    rintro rfl
    exact hy' (hno hy)
  have a2 : x ≠ y' := by
    rintro rfl
    exact hx' (hno hx.symm).symm
  obtain ⟨n, hn, e1, e2⟩ := h.exists_match hx.symm hx'.symm hy.symm hy'.symm hxy.ne a1 a2 hne
  have := hStep_adj_of_switch F P hP hlen H hn.isMatch hn.adj hxy (by rw [e1]; exact a2.symm)
  rwa [e1, e2] at this

/-- The same edge gives, after two rounds, all pairs between its own two sides. -/
theorem IsSplit.spread_two {S ι : Type*} [Fintype S] (F : SimpleGraph S) (P : List (List S))
    (hP : IsPathBlocks F P) (hlen : ∀ l ∈ P, l.length = 2) {H : SimpleGraph S} {m : S → S}
    {κ : S → ι} {σ : S → Bool} {B : Finset ι} (h : IsSplit H m κ σ B) {x' y' : S}
    (hxy : H.Adj x' y') (hno : κ x' = κ y' → σ x' = σ y') {x y : S} (hx : κ x = κ x')
    (hx' : σ x = σ x') (hy : κ y = κ y') (hy' : σ y = σ y') (hne : x ≠ y) :
    (FMS1.hStep F (FMS1.hStep F H)).Adj x y := by
  have h1 : (FMS1.hStep F H).Adj (m x) (m y) := by
    refine h.spread F P hP hlen hxy hno (by rw [h.cls, hx]) ?_ (by rw [h.cls, hy]) ?_ ?_
    · rw [h.side, hx']; cases σ x' <;> simp
    · rw [h.side, hy']; cases σ y' <;> simp
    · exact fun e => hne (by rw [← h.isMatch.1 x, e, h.isMatch.1])
  have h' := h.mono (le_hStep F H)
  have := hStep_adj_of_switch F P hP hlen _ h'.isMatch h'.adj h1 (by
    rw [h.isMatch.1]
    intro e
    have e3 : κ x = κ y := by rw [← e, h.cls]
    have e4 := h.side y
    rw [e, hx', hy', hno (by rw [← hx, e3, hy])] at e4
    revert e4
    cases σ y' <;> simp)
  rwa [h.isMatch.1, h.isMatch.1] at this

/-- Progress: an edge that is not explained by the partition into classes gives, two rounds later, a
partition with a smaller value of `2 * (number of classes) + (number of classes listed in B)`. -/
theorem IsSplit.progress {S ι : Type*} [Fintype S] [DecidableEq ι] (F : SimpleGraph S)
    (P : List (List S)) (hP : IsPathBlocks F P) (hlen : ∀ l ∈ P, l.length = 2) {H : SimpleGraph S}
    {m : S → S} {κ : S → ι} {σ : S → Bool} {B : Finset ι} (h : IsSplit H m κ σ B) {x' y' : S}
    (hxy : H.Adj x' y') (hno : κ x' = κ y' → σ x' = σ y') (hB : κ x' = κ y' → κ x' ∈ B) :
    ∃ (κ' : S → ι) (σ' : S → Bool) (B' : Finset ι),
      IsSplit (FMS1.hStep F (FMS1.hStep F H)) m κ' σ' B' ∧
      2 * (Finset.univ.image κ').card + B'.card + 1 ≤ 2 * (Finset.univ.image κ).card + B.card := by
  have hle : FMS1.hStep F H ≤ FMS1.hStep F (FMS1.hStep F H) := le_hStep F _
  have h2 := h.mono ((le_hStep F H).trans hle)
  have hb : ∀ {a b c : Bool}, a ≠ b → c ≠ b → a = c := by decide
  by_cases hk : κ x' = κ y'
  · refine ⟨κ, σ, B.erase (κ x'), ⟨h.isMatch, h.cls, h.side, h2.cross, ?_⟩, ?_⟩
    · intro u v huv hne hu
      by_cases e1 : κ u = κ x'
      · by_cases e2 : σ u = σ v
        · by_cases e3 : σ u = σ x'
          · exact h.spread_two F P hP hlen hxy hno e1 e3 (by rw [← huv, e1, hk])
              (by rw [← e2, e3, hno hk]) hne
          · exact hle (h.spread F P hP hlen hxy hno e1 e3 (by rw [← huv, e1, hk])
              (by rw [← e2, ← hno hk]; exact e3) hne)
        · exact h2.cross u v huv e2
      · exact h2.full u v huv hne fun hu' => hu (Finset.mem_erase.2 ⟨e1, hu'⟩)
    · have := Finset.card_erase_add_one (hB hk)
      omega
  · -- all pairs between the two classes, on the sides given by the edge
    have hc : ∀ u v, κ u = κ x' → κ v = κ y' → ((σ u = σ x') ↔ (σ v = σ y')) →
        (FMS1.hStep F (FMS1.hStep F H)).Adj u v := by
      intro u v hu hv hs
      have hne : u ≠ v := fun e => hk (by rw [← hu, e, hv])
      by_cases e : σ u = σ x'
      · exact h.spread_two F P hP hlen hxy hno hu e hv (hs.1 e) hne
      · exact hle (h.spread F P hP hlen hxy hno hu e hv (fun e' => e (hs.2 e')) hne)
    have hb1 : ∀ a b c d : Bool, a ≠ xor b (c == d) → (a = c ↔ b = d) := by decide
    refine ⟨fun w => if κ w = κ y' then κ x' else κ w,
      fun w => if κ w = κ y' then xor (σ w) (σ x' == σ y') else σ w, insert (κ x') B,
      ⟨h.isMatch, fun w => by simp only [h.cls], fun w => ?_, ?_, ?_⟩, ?_⟩
    · simp only [h.cls, h.side]
      split_ifs <;> simp
    · intro u v h3 h4
      by_cases hu : κ u = κ y' <;> by_cases hv : κ v = κ y' <;>
        simp only [hu, hv, if_true, if_false] at h3 h4
      · exact h2.cross u v (hu.trans hv.symm) fun e => h4 (by rw [e])
      · exact (hc v u h3.symm hu (hb1 _ _ _ _ h4.symm)).symm
      · exact hc u v h3 hv (hb1 _ _ _ _ h4)
      · exact h2.cross u v h3 h4
    · intro u v h3 hne h4
      by_cases hu : κ u = κ y'
      · simp [hu] at h4
      · by_cases hv : κ v = κ y'
        · simp only [hu, hv, if_true, if_false] at h3 h4
          simp [h3] at h4
        · simp only [hu, hv, if_false] at h3 h4
          exact h2.full u v h3 hne fun h5 => h4 (Finset.mem_insert_of_mem h5)
    · have h5 : (Finset.univ.image fun w => if κ w = κ y' then κ x' else κ w) ⊆
          (Finset.univ.image κ).erase (κ y') := by
        intro i hi
        obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hi
        refine Finset.mem_erase.2 ⟨?_, ?_⟩
        · split_ifs with h6
          · exact hk
          · exact h6
        · split_ifs
          · exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
          · exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have h6 := Finset.card_le_card h5
      have h7 := Finset.card_erase_add_one
        (Finset.mem_image_of_mem κ (Finset.mem_univ y'))
      have h8 := Finset.card_insert_le (κ x') B
      omega

/-- Claim E: with `g` classes, `h` of them listed in `B`, at time `j`, the process stops within
`3 (2g + h - 2)` further rounds. -/
theorem runningTime_le_of_isSplit {S ι : Type*} [Fintype S] [Nonempty S] [DecidableEq ι]
    (F : SimpleGraph S) (P : List (List S)) (hP : IsPathBlocks F P)
    (hlen : ∀ l ∈ P, l.length = 2) (H : SimpleGraph S) (m : S → S) :
    ∀ (n j : ℕ) (κ : S → ι) (σ : S → Bool) (B : Finset ι),
      IsSplit (FMS1.hProcess F H j) m κ σ B →
      2 * (Finset.univ.image κ).card + B.card ≤ n + 2 → FMS1.runningTime F H ≤ j + 3 * n := by
  intro n
  induction n with
  | zero =>
    intro j κ σ B h hn
    by_contra hj
    obtain ⟨x, y, hxy, hs⟩ := exists_new_adj (show j < FMS1.runningTime F H by omega)
    obtain ⟨κ', σ', B', -, h2⟩ := (h.mono (le_hStep F _)).progress F P hP hlen hs
      (fun e => by_contra fun e' => hxy (h.cross x y e e'))
      (fun e => by_contra fun e' => hxy (h.full x y e hs.ne e'))
    have : 0 < (Finset.univ.image κ').card :=
      Finset.card_pos.2 (Finset.univ_nonempty.image _)
    omega
  | succ n ih =>
    intro j κ σ B h hn
    by_cases hj : FMS1.runningTime F H ≤ j
    · omega
    obtain ⟨x, y, hxy, hs⟩ := exists_new_adj (not_le.1 hj)
    obtain ⟨κ', σ', B', h1, h2⟩ := (h.mono (le_hStep F _)).progress F P hP hlen hs
      (fun e => by_contra fun e' => hxy (h.cross x y e e'))
      (fun e => by_contra fun e' => hxy (h.full x y e hs.ne e'))
    rw [← hProcess_succ, ← hProcess_succ, ← hProcess_succ] at h1
    have := ih (j + 1 + 1 + 1) κ' σ' B' h1 (by omega)
    omega

/-- Perfect matchings. If `F` consists of `c ≥ 1` disjoint edges and has no other vertices, then the
`F`-process on the vertex set of `F` itself, from any graph `H` that contains `F`, stops within
`6c - 6` rounds. -/
theorem lem_forest_matching {S : Type*} [Fintype S] (F : SimpleGraph S) (P : List (List S))
    (hP : IsPathBlocks F P) (hne : P ≠ []) (hlen : ∀ l ∈ P, l.length = 2)
    (H : SimpleGraph S) (hH : F ≤ H) :
    FMS1.runningTime F H + 6 ≤ 6 * P.length := by
  classical
  -- the class of a vertex is its list, the side tells whether it is the first entry
  have h0 : ∀ w, ∃ l ∈ P, w ∈ l := fun w => List.mem_flatten.1 (hP.mem w)
  choose κ hκP hκ using h0
  have hdisj := (List.nodup_flatten.1 hP.nodup).2
  have huniq : ∀ l ∈ P, ∀ w ∈ l, κ w = l := by
    intro l hl w hw
    by_contra hne'
    have hs : Std.Symm (fun a b : List S => List.Disjoint a b) := ⟨fun _ _ h => h.symm⟩
    exact hdisj.forall (hκP w) hl hne' (hκ w) hw
  let σ : S → Bool := fun w => decide ((κ w).head? = some w)
  have hpair : ∀ w, ∃ a b, a ≠ b ∧ κ w = [a, b] ∧ κ a = [a, b] ∧ κ b = [a, b] ∧
      σ a = true ∧ σ b = false ∧ (w = a ∨ w = b) := by
    intro w
    obtain ⟨a, b, hab⟩ := List.length_eq_two.1 (hlen _ (hκP w))
    have hl : [a, b] ∈ P := hab ▸ hκP w
    have h1 := (List.nodup_flatten.1 hP.nodup).1 _ hl
    have ha : κ a = [a, b] := huniq _ hl a (by simp)
    have hb : κ b = [a, b] := huniq _ hl b (by simp)
    have hne' : a ≠ b := by simpa using h1
    have hw := hκ w
    rw [hab] at hw
    exact ⟨a, b, hne', hab, ha, hb, by simp [σ, ha], by simp [σ, hb, hne'], by simpa using hw⟩
  have hex : ∀ w, ∃ v, κ v = κ w ∧ σ v = !σ w := by
    intro w
    obtain ⟨a, b, -, h1, h2, h3, h4, h5, rfl | rfl⟩ := hpair w
    · exact ⟨b, h3.trans h1.symm, by rw [h4, h5]; rfl⟩
    · exact ⟨a, h2.trans h1.symm, by rw [h4, h5]; rfl⟩
  have hinj : ∀ u v, κ u = κ v → σ u = σ v → u = v := by
    intro u v h1 h2
    obtain ⟨a, b, -, h3, -, -, h4, h5, hu⟩ := hpair u
    obtain ⟨c, d, -, h6, -, -, h7, h8, hv⟩ := hpair v
    rw [h3, h6] at h1
    simp only [List.cons.injEq, and_true] at h1
    obtain ⟨rfl, rfl⟩ := h1
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp_all
  choose m hm1 hm2 using hex
  have hadj : ∀ u v, κ u = κ v → u ≠ v → H.Adj u v := by
    intro u v h1 h2
    obtain ⟨a, b, -, h3, -, -, -, -, hu⟩ := hpair u
    have hv := hκ v
    rw [← h1, h3] at hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    refine hH ((hP.adj_iff u v).2 ⟨[a, b], h3 ▸ hκP u, ?_⟩)
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact absurd rfl h2
    · exact Or.inl (List.infix_refl _)
    · exact Or.inr (List.infix_refl _)
    · exact absurd rfl h2
  have hsplit : IsSplit (FMS1.hProcess F H 0) m κ σ ∅ := by
    refine ⟨⟨fun w => hinj _ _ (by rw [hm1, hm1]) (by rw [hm2, hm2, Bool.not_not]), ?_⟩,
      hm1, hm2, fun u v h1 h2 => hadj u v h1 fun e => h2 (by rw [e]),
      fun u v h1 h2 _ => hadj u v h1 h2⟩
    intro w e
    have := hm2 w
    rw [e] at this
    revert this
    cases σ w <;> simp
  have hpos : 0 < P.length := List.length_pos_iff.2 hne
  haveI : Nonempty S := by
    obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil P hne
    obtain ⟨a, -⟩ := List.exists_mem_of_ne_nil l (hP.ne_nil l hl)
    exact ⟨a⟩
  have hcard : (Finset.univ.image κ).card ≤ P.length := by
    refine (Finset.card_le_card (t := P.toFinset) ?_).trans (List.toFinset_card_le P)
    intro l hl
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hl
    exact List.mem_toFinset.2 (hκP w)
  have := runningTime_le_of_isSplit F P hP hlen H m (2 * P.length - 2) 0 κ σ ∅ hsplit
    (by rw [Finset.card_empty]; omega)
  omega

end EveryCaterpillar
