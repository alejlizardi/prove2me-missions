/-
# Chains of gadgets, abstractly (NEST §1, Lemmas N1, N3, in directed form)

Setting: a digraph `A` on ℕ (for H_σ: the orientation of `Orient.lean`, in which every PC path is, up to
reversal, a directed path). A chain `C` has pieces `j < K`; piece `j` has gates `a j`, `b j`, interior `I j` with
corners `c j`, `w j`, and cut vertices `z j`, `z (j+1)`. `M j = {a j, b j} ∪ I j`. Only the arcs that NEST (E)
lists, oriented, are allowed between `M j` (resp. `I j`) and the rest of the chain's vertex set `X`:
  into M j: z j → a j, z (j+1) → b j;      out of M j: a j → z (j+1), b j → z j;
  into I j: a j → w j, b j → c j;          out of I j: c j → a j, w j → b j.

* `pass`  (≈ N1 + the middle-piece part of N2): a path with no end in `M j` meets `M j` in ≤ 1 vertex, and if
  it meets it, it contains `z j` and `z (j+1)`.
* `endp`  (= N3(b)): a path with at most one end in `I j` meets `M j` in ≤ L + 3 vertices.
* `inside` (= N3(c)): a path with both ends in `I j` has ≤ max(R, M₂ + 1) vertices.
-/
import RhoMinLean.Dir

namespace RhoMin

structure ChainData where
  K : ℕ
  z : ℕ → ℕ
  a : ℕ → ℕ
  b : ℕ → ℕ
  c : ℕ → ℕ
  w : ℕ → ℕ
  I : ℕ → Finset ℕ
  X : Finset ℕ

def ChainData.M (C : ChainData) (j : ℕ) : Finset ℕ := insert (C.a j) (insert (C.b j) (C.I j))

structure IsChain (A : ℕ → ℕ → Prop) (C : ChainData) : Prop where
  cover : ∀ x ∈ C.X, x = C.z 0 ∨ ∃ j < C.K, x ∈ C.M j ∨ x = C.z (j + 1)
  Mdisj : ∀ i < C.K, ∀ j < C.K, i ≠ j → ∀ x, x ∈ C.M i → x ∉ C.M j
  zM : ∀ i ≤ C.K, ∀ j < C.K, C.z i ∉ C.M j
  zne : ∀ i ≤ C.K, ∀ j ≤ C.K, C.z i = C.z j → i = j
  aI : ∀ j < C.K, C.a j ∉ C.I j
  bI : ∀ j < C.K, C.b j ∉ C.I j
  ab : ∀ j < C.K, C.a j ≠ C.b j
  inM : ∀ j < C.K, ∀ u v, u ∈ C.X → v ∈ C.X → u ∉ C.M j → v ∈ C.M j → A u v →
    (u = C.z j ∧ v = C.a j) ∨ (u = C.z (j + 1) ∧ v = C.b j)
  outM : ∀ j < C.K, ∀ u v, u ∈ C.X → v ∈ C.X → u ∈ C.M j → v ∉ C.M j → A u v →
    (u = C.a j ∧ v = C.z (j + 1)) ∨ (u = C.b j ∧ v = C.z j)
  inI : ∀ j < C.K, ∀ u v, u ∈ C.X → v ∈ C.X → u ∉ C.I j → v ∈ C.I j → A u v →
    (u = C.a j ∧ v = C.w j) ∨ (u = C.b j ∧ v = C.c j)
  outI : ∀ j < C.K, ∀ u v, u ∈ C.X → v ∈ C.X → u ∈ C.I j → v ∉ C.I j → A u v →
    (u = C.c j ∧ v = C.a j) ∨ (u = C.w j ∧ v = C.b j)

/-- Every directed simple path inside `S` has at most `R` vertices. -/
def BoundR (A : ℕ → ℕ → Prop) (S : Finset ℕ) (R : ℕ) : Prop :=
  ∀ l : List ℕ, l.Nodup → Walk A l → (∀ x ∈ l, x ∈ S) → l.length ≤ R

/-- Every directed simple path inside `S` with an end at a corner has at most `L` vertices. -/
def BoundL (A : ℕ → ℕ → Prop) (S : Finset ℕ) (c w L : ℕ) : Prop :=
  ∀ l : List ℕ, l.Nodup → Walk A l → (∀ x ∈ l, x ∈ S) → (IsEnd c l ∨ IsEnd w l) → l.length ≤ L

/-- Two disjoint directed simple paths inside `S`, one with an end at `c`, one with an end at `w`, have
at most `M` vertices together. -/
def BoundM (A : ℕ → ℕ → Prop) (S : Finset ℕ) (c w M : ℕ) : Prop :=
  ∀ l₁ l₂ : List ℕ, l₁.Nodup → l₂.Nodup → Walk A l₁ → Walk A l₂ → (∀ x ∈ l₁, x ∈ S) →
    (∀ x ∈ l₂, x ∈ S) → (∀ x ∈ l₁, x ∉ l₂) → IsEnd c l₁ → IsEnd w l₂ → l₁.length + l₂.length ≤ M

variable {A : ℕ → ℕ → Prop}

/-! ### Decomposition helpers -/

theorem isEnd_head (s r : List ℕ) (hs : s ≠ []) : IsEnd (s.head hs) (s ++ r) := by
  left; cases s with
  | nil => exact absurd rfl hs
  | cons x s => simp

theorem isEnd_last (r t : List ℕ) (ht : t ≠ []) : IsEnd (t.getLast ht) (r ++ t) := by
  right; rw [List.getLast?_append, List.getLast?_eq_some_getLast ht]; simp

theorem seg_out {X S T : Finset ℕ}
    (hS : ∀ u v, u ∈ X → v ∈ X → A u v → u ∉ T → v ∉ T → (u ∈ S ↔ v ∈ S))
    {s : List ℕ} (hw : Walk A s) (hX : ∀ x ∈ s, x ∈ X) (hT : ∀ x ∈ s, x ∉ T)
    (h : s = [] ∨ ∃ e ∈ s, e ∉ S) : ∀ x ∈ s, x ∉ S := by
  rcases allin_or_allout X S T hS s hw hX hT with h' | h'
  · rcases h with rfl | ⟨e, he, heS⟩
    · simp
    · exact absurd (h' e he) heS
  · exact h'

theorem seg_in {X S T : Finset ℕ}
    (hS : ∀ u v, u ∈ X → v ∈ X → A u v → u ∉ T → v ∉ T → (u ∈ S ↔ v ∈ S))
    {s : List ℕ} (hw : Walk A s) (hX : ∀ x ∈ s, x ∈ X) (hT : ∀ x ∈ s, x ∉ T)
    {e : ℕ} (he : e ∈ s) (heS : e ∈ S) : ∀ x ∈ s, x ∈ S := by
  rcases allin_or_allout X S T hS s hw hX hT with h' | h'
  · exact h'
  · exact absurd heS (h' e he)

/-- Everything about `Q = s ++ p :: t`. -/
theorem decomp1 {Q s t : List ℕ} {p : ℕ} (hQ : Q = s ++ p :: t) (hnd : Q.Nodup) (hw : Walk A Q) :
    Walk A s ∧ Walk A t ∧ s.Nodup ∧ t.Nodup ∧ p ∉ s ∧ p ∉ t ∧ (∀ x ∈ s, x ∉ t) ∧
    (∀ hs : s ≠ [], A (s.getLast hs) p) ∧ (∀ ht : t ≠ [], A p (t.head ht)) ∧
    (∀ hs : s ≠ [], IsEnd (s.head hs) Q) ∧ (∀ ht : t ≠ [], IsEnd (t.getLast ht) Q) := by
  subst hQ
  have hpt : Walk A (p :: t) := hw.right
  refine ⟨hw.left, (walk_cons_iff p t).1 hpt |>.1, by grind, by grind, by grind, by grind, by grind,
    fun hs => hw.junc_left hs, fun ht => hpt.junc_right ht, fun hs => isEnd_head s _ hs,
    fun ht => ?_⟩
  have := isEnd_last (s ++ [p]) t ht
  simpa using this

/-- Everything about `Q = s ++ p :: (m ++ q :: t)`. -/
theorem decomp2 {Q s m t : List ℕ} {p q : ℕ} (hQ : Q = s ++ p :: (m ++ q :: t)) (hnd : Q.Nodup)
    (hw : Walk A Q) :
    Walk A s ∧ Walk A m ∧ Walk A t ∧ s.Nodup ∧ m.Nodup ∧ t.Nodup ∧
    p ∉ s ∧ p ∉ m ∧ p ∉ t ∧ q ∉ s ∧ q ∉ m ∧ q ∉ t ∧ (∀ x ∈ s, x ∉ t) ∧
    (∀ hs : s ≠ [], A (s.getLast hs) p) ∧ (∀ hm : m ≠ [], A p (m.head hm)) ∧
    (∀ hm : m ≠ [], A (m.getLast hm) q) ∧ (∀ ht : t ≠ [], A q (t.head ht)) ∧
    (∀ hs : s ≠ [], IsEnd (s.head hs) Q) ∧ (∀ ht : t ≠ [], IsEnd (t.getLast ht) Q) := by
  subst hQ
  have h1 : Walk A (p :: (m ++ q :: t)) := hw.right
  have h2 : Walk A (m ++ q :: t) := ((walk_cons_iff _ _).1 h1).1
  have h3 : Walk A (q :: t) := h2.right
  refine ⟨hw.left, h2.left, ((walk_cons_iff _ _).1 h3).1, by grind, by grind, by grind, by grind,
    by grind, by grind, by grind, by grind, by grind, by grind,
    fun hs => hw.junc_left hs, fun hm => ?_, fun hm => h2.junc_left hm, fun ht => h3.junc_right ht,
    fun hs => isEnd_head s _ hs, fun ht => ?_⟩
  · have := h1.junc_right (t := m ++ q :: t) (by simp)
    rwa [List.head_append_of_ne_nil hm] at this
  · have := isEnd_last (s ++ p :: m ++ [q]) t ht
    simpa using this

theorem not_mem_pair {x p q : ℕ} (h1 : x ≠ p) (h2 : x ≠ q) : x ∉ ({p, q} : Finset ℕ) := by
  simp [h1, h2]


theorem seg_out_end {X S T : Finset ℕ}
    (hS : ∀ u v, u ∈ X → v ∈ X → A u v → u ∉ T → v ∉ T → (u ∈ S ↔ v ∈ S))
    {Q s : List ℕ} (hw : Walk A s) (hX : ∀ x ∈ s, x ∈ X) (hT : ∀ x ∈ s, x ∉ T)
    (hend : ∀ x, IsEnd x Q → x ∉ S)
    (he : (∀ hs : s ≠ [], IsEnd (s.head hs) Q) ∨ (∀ hs : s ≠ [], IsEnd (s.getLast hs) Q)) :
    ∀ x ∈ s, x ∉ S := by
  refine seg_out hS hw hX hT ?_
  by_cases hs : s = []
  · exact Or.inl hs
  · rcases he with he | he
    · exact Or.inr ⟨_, List.head_mem hs, hend _ (he hs)⟩
    · exact Or.inr ⟨_, List.getLast_mem hs, hend _ (he hs)⟩

variable {C : ChainData}

theorem portsM (hC : IsChain A C) {j : ℕ} (hj : j < C.K) :
    ∀ u v, u ∈ C.X → v ∈ C.X → A u v → u ∉ ({C.z j, C.z (j + 1)} : Finset ℕ) →
      v ∉ ({C.z j, C.z (j + 1)} : Finset ℕ) → (u ∈ C.M j ↔ v ∈ C.M j) := by
  intro u v hu hv huv hut hvt
  constructor
  · intro huM; by_contra hvM
    rcases hC.outM j hj u v hu hv huM hvM huv with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp at hvt
  · intro hvM; by_contra huM
    rcases hC.inM j hj u v hu hv huM hvM huv with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp at hut

theorem portsI (hC : IsChain A C) {j : ℕ} (hj : j < C.K) :
    ∀ u v, u ∈ C.X → v ∈ C.X → A u v → u ∉ ({C.a j, C.b j} : Finset ℕ) →
      v ∉ ({C.a j, C.b j} : Finset ℕ) → (u ∈ C.I j ↔ v ∈ C.I j) := by
  intro u v hu hv huv hut hvt
  constructor
  · intro huI; by_contra hvI
    rcases hC.outI j hj u v hu hv huI hvI huv with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp at hvt
  · intro hvI; by_contra huI
    rcases hC.inI j hj u v hu hv huI hvI huv with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp at hut

/-- **Passing a piece** (N1 and the middle pieces of N2): a path with no end in `M j` meets `M j` in at most
one vertex, and if it meets it, it contains both cut vertices `z j`, `z (j+1)`. -/
theorem pass (hC : IsChain A C) {j : ℕ} (hj : j < C.K) {Q : List ℕ} (hnd : Q.Nodup) (hw : Walk A Q)
    (hX : ∀ x ∈ Q, x ∈ C.X) (hend : ∀ x, IsEnd x Q → x ∉ C.M j) :
    cnt (C.M j) Q ≤ 1 ∧ (cnt (C.M j) Q ≠ 0 → C.z j ∈ Q ∧ C.z (j + 1) ∈ Q) := by
  have hpq : C.z j ≠ C.z (j + 1) := fun h => by
    have := hC.zne j (by omega) (j + 1) (by omega) h; omega
  have hpM : C.z j ∉ C.M j := hC.zM j (by omega) j hj
  have hqM : C.z (j + 1) ∉ C.M j := hC.zM (j + 1) (by omega) j hj
  have hS := portsM hC hj
  rcases split2 Q (C.z j) (C.z (j + 1)) hpq with
    ⟨hp, hq⟩ | ⟨s, t, hQ, hq⟩ | ⟨s, t, hQ, hp⟩ | ⟨s, m, t, hQ⟩ | ⟨s, m, t, hQ⟩
  · have hout := seg_out hS hw hX (fun x hx => not_mem_pair (fun e => hp (e ▸ hx))
      (fun e => hq (e ▸ hx))) (by
        cases Q with
        | nil => exact Or.inl rfl
        | cons x l => exact Or.inr ⟨x, by simp, hend x (Or.inl rfl)⟩)
    simp [cnt_eq_zero hout]
  · obtain ⟨hws, hwt, -, -, hps, hpt, -, -, -, hs, ht⟩ := decomp1 hQ hnd hw
    subst hQ
    have h1 := seg_out_end hS hws (fun x hx => hX x (by simp [hx]))
      (fun x hx => not_mem_pair (fun e => hps (e ▸ hx)) (fun e => hq (by simp [← e, hx]))) hend
      (Or.inl hs)
    have h2 := seg_out_end hS hwt (fun x hx => hX x (by simp [hx]))
      (fun x hx => not_mem_pair (fun e => hpt (e ▸ hx)) (fun e => hq (by simp [← e, hx]))) hend
      (Or.inr ht)
    simp [cnt_append, cnt_cons, cnt_eq_zero h1, cnt_eq_zero h2, hpM]
  · obtain ⟨hws, hwt, -, -, hps, hpt, -, -, -, hs, ht⟩ := decomp1 hQ hnd hw
    subst hQ
    have h1 := seg_out_end hS hws (fun x hx => hX x (by simp [hx]))
      (fun x hx => not_mem_pair (fun e => hp (by simp [← e, hx])) (fun e => hps (e ▸ hx))) hend
      (Or.inl hs)
    have h2 := seg_out_end hS hwt (fun x hx => hX x (by simp [hx]))
      (fun x hx => not_mem_pair (fun e => hp (by simp [← e, hx])) (fun e => hpt (e ▸ hx))) hend
      (Or.inr ht)
    simp [cnt_append, cnt_cons, cnt_eq_zero h1, cnt_eq_zero h2, hqM]
  · obtain ⟨hws, hwm, hwt, -, hndm, -, hps, hpm, hpt, hqs, hqm, hqt, -, -, hin, hout, -, hs, ht⟩ :=
      decomp2 hQ hnd hw
    subst hQ
    have h1 := seg_out_end hS hws (fun x hx => hX x (by simp [hx]))
      (fun x hx => not_mem_pair (fun e => hps (e ▸ hx)) (fun e => hqs (e ▸ hx))) hend (Or.inl hs)
    have h2 := seg_out_end hS hwt (fun x hx => hX x (by simp [hx]))
      (fun x hx => not_mem_pair (fun e => hpt (e ▸ hx)) (fun e => hqt (e ▸ hx))) hend (Or.inr ht)
    have hm : cnt (C.M j) m ≤ 1 := by
      by_cases hm0 : m = []
      · simp [hm0, cnt]
      by_cases hmo : ∀ x ∈ m, x ∉ C.M j
      · simp [cnt_eq_zero hmo]
      push Not at hmo
      obtain ⟨e, he, heM⟩ := hmo
      have hmX : ∀ x ∈ m, x ∈ C.X := fun x hx => hX x (by simp [hx])
      have hmT : ∀ x ∈ m, x ∉ ({C.z j, C.z (j + 1)} : Finset ℕ) :=
        fun x hx => not_mem_pair (fun e => hpm (e ▸ hx)) (fun e => hqm (e ▸ hx))
      have hall := seg_in hS hwm hmX hmT he heM
      have e1 := hC.inM j hj _ _ (hX _ (by simp)) (hmX _ (List.head_mem hm0)) hpM
        (hall _ (List.head_mem hm0)) (hin hm0)
      have e2 := hC.outM j hj _ _ (hmX _ (List.getLast_mem hm0)) (hX _ (by simp))
        (hall _ (List.getLast_mem hm0)) hqM (hout hm0)
      have hhl : m.head hm0 = m.getLast hm0 := by
        rcases e1 with ⟨_, e1⟩ | ⟨e1, _⟩
        · rcases e2 with ⟨e2, _⟩ | ⟨_, e2⟩
          · rw [e1, e2]
          · exact absurd e2.symm hpq
        · exact absurd e1 hpq
      have := length_one_of_head_eq_last hndm hm0 hhl
      exact (cnt_le_length _ _).trans this.le
    refine ⟨?_, fun _ => ⟨by simp, by simp⟩⟩
    simp only [cnt_append, cnt_cons, cnt_eq_zero h1, cnt_eq_zero h2, hpM, hqM, ite_false]
    omega
  · obtain ⟨hws, hwm, hwt, -, hndm, -, hps, hpm, hpt, hqs, hqm, hqt, -, -, hin, hout, -, hs, ht⟩ :=
      decomp2 hQ hnd hw
    subst hQ
    have h1 := seg_out_end hS hws (fun x hx => hX x (by simp [hx]))
      (fun x hx => not_mem_pair (fun e => hqs (e ▸ hx)) (fun e => hps (e ▸ hx))) hend (Or.inl hs)
    have h2 := seg_out_end hS hwt (fun x hx => hX x (by simp [hx]))
      (fun x hx => not_mem_pair (fun e => hqt (e ▸ hx)) (fun e => hpt (e ▸ hx))) hend (Or.inr ht)
    have hm : cnt (C.M j) m ≤ 1 := by
      by_cases hm0 : m = []
      · simp [hm0, cnt]
      by_cases hmo : ∀ x ∈ m, x ∉ C.M j
      · simp [cnt_eq_zero hmo]
      push Not at hmo
      obtain ⟨e, he, heM⟩ := hmo
      have hmX : ∀ x ∈ m, x ∈ C.X := fun x hx => hX x (by simp [hx])
      have hmT : ∀ x ∈ m, x ∉ ({C.z j, C.z (j + 1)} : Finset ℕ) :=
        fun x hx => not_mem_pair (fun e => hqm (e ▸ hx)) (fun e => hpm (e ▸ hx))
      have hall := seg_in hS hwm hmX hmT he heM
      have e1 := hC.inM j hj _ _ (hX _ (by simp)) (hmX _ (List.head_mem hm0)) hqM
        (hall _ (List.head_mem hm0)) (hin hm0)
      have e2 := hC.outM j hj _ _ (hmX _ (List.getLast_mem hm0)) (hX _ (by simp))
        (hall _ (List.getLast_mem hm0)) hpM (hout hm0)
      have hhl : m.head hm0 = m.getLast hm0 := by
        rcases e1 with ⟨e1, _⟩ | ⟨_, e1⟩
        · exact absurd e1.symm hpq
        · rcases e2 with ⟨_, e2⟩ | ⟨e2, _⟩
          · exact absurd e2 hpq
          · rw [e1, e2]
      have := length_one_of_head_eq_last hndm hm0 hhl
      exact (cnt_le_length _ _).trans this.le
    refine ⟨?_, fun _ => ⟨by simp, by simp⟩⟩
    simp only [cnt_append, cnt_cons, cnt_eq_zero h1, cnt_eq_zero h2, hpM, hqM, ite_false]
    omega


theorem head?_left (s r : List ℕ) (hs : s ≠ []) : (s ++ r).head? = some (s.head hs) := by
  cases s with
  | nil => exact absurd rfl hs
  | cons x s => simp

theorem getLast?_right (r t : List ℕ) (ht : t ≠ []) : (r ++ t).getLast? = some (t.getLast ht) := by
  rw [List.getLast?_append, List.getLast?_eq_some_getLast ht]; simp

theorem cnt_insert_le (a : ℕ) (S : Finset ℕ) :
    ∀ l : List ℕ, l.Nodup → cnt (insert a S) l ≤ cnt S l + (if a ∈ l then 1 else 0)
  | [], _ => by simp [cnt]
  | y :: l, hnd => by
    have ih := cnt_insert_le a S l (List.nodup_cons.1 hnd).2
    have hy := (List.nodup_cons.1 hnd).1
    rw [cnt_cons, cnt_cons]
    by_cases hya : y = a
    · subst hya
      have h0 : cnt (insert y S) l ≤ cnt S l := by simpa [hy] using ih
      simp only [Finset.mem_insert_self, List.mem_cons_self, ite_true]
      split_ifs <;> omega
    · have e1 : (y ∈ insert a S) ↔ y ∈ S := by simp [Finset.mem_insert, hya]
      have e2 : (a ∈ y :: l) ↔ a ∈ l := by simp [Ne.symm hya]
      simp only [e1, e2]
      split_ifs at ih ⊢ <;> omega

/-- A segment inside `I j` that is followed by a gate ends at a corner, so it has ≤ L vertices. -/
theorem left_seg_le (hC : IsChain A C) {j : ℕ} (hj : j < C.K) {L : ℕ}
    (hL : BoundL A (C.I j) (C.c j) (C.w j) L) {s : List ℕ} (hnd : s.Nodup) (hw : Walk A s)
    (hsX : ∀ x ∈ s, x ∈ C.X) (hsI : ∀ x ∈ s, x ∈ C.I j) (hs : s ≠ []) {g : ℕ} (hgX : g ∈ C.X)
    (hgI : g ∉ C.I j) (harc : A (s.getLast hs) g) : s.length ≤ L := by
  have hl := List.getLast?_eq_some_getLast hs
  rcases hC.outI j hj _ g (hsX _ (List.getLast_mem hs)) hgX (hsI _ (List.getLast_mem hs)) hgI harc
    with ⟨e, _⟩ | ⟨e, _⟩
  · exact hL s hnd hw hsI (Or.inl (Or.inr (by rw [hl, e])))
  · exact hL s hnd hw hsI (Or.inr (Or.inr (by rw [hl, e])))

/-- A segment inside `I j` that is preceded by a gate starts at a corner, so it has ≤ L vertices. -/
theorem right_seg_le (hC : IsChain A C) {j : ℕ} (hj : j < C.K) {L : ℕ}
    (hL : BoundL A (C.I j) (C.c j) (C.w j) L) {t : List ℕ} (hnd : t.Nodup) (hw : Walk A t)
    (htX : ∀ x ∈ t, x ∈ C.X) (htI : ∀ x ∈ t, x ∈ C.I j) (ht : t ≠ []) {g : ℕ} (hgX : g ∈ C.X)
    (hgI : g ∉ C.I j) (harc : A g (t.head ht)) : t.length ≤ L := by
  have hh := List.head?_eq_some_head ht
  rcases hC.inI j hj g _ hgX (htX _ (List.head_mem ht)) hgI (htI _ (List.head_mem ht)) harc
    with ⟨_, e⟩ | ⟨_, e⟩
  · exact hL t hnd hw htI (Or.inr (Or.inl (by rw [hh, e])))
  · exact hL t hnd hw htI (Or.inl (Or.inl (by rw [hh, e])))

/-- In or out: the count of a segment that avoids the gates. -/
theorem seg_cnt_le (hC : IsChain A C) {j : ℕ} (hj : j < C.K) {s : List ℕ} (hw : Walk A s)
    (hsX : ∀ x ∈ s, x ∈ C.X) (hsT : ∀ x ∈ s, x ∉ ({C.a j, C.b j} : Finset ℕ)) {B : ℕ}
    (hin : (∀ x ∈ s, x ∈ C.I j) → s ≠ [] → s.length ≤ B) :
    cnt (C.I j) s ≤ B ∧ (cnt (C.I j) s ≠ 0 → s ≠ [] ∧ ∀ x ∈ s, x ∈ C.I j) := by
  rcases allin_or_allout C.X (C.I j) {C.a j, C.b j} (portsI hC hj) s hw hsX hsT with h | h
  · by_cases hs : s = []
    · subst hs; simp [cnt]
    · exact ⟨(cnt_le_length _ _).trans (hin h hs), fun _ => ⟨hs, h⟩⟩
  · simp [cnt_eq_zero h]

/-- **N3(b).** A path with at most one end in `I j` meets `I j` in at most `L + 1` vertices and `M j` in at most `L + 3`. -/
theorem endp (hC : IsChain A C) {j : ℕ} (hj : j < C.K) {L : ℕ}
    (hL : BoundL A (C.I j) (C.c j) (C.w j) L) {Q : List ℕ} (hnd : Q.Nodup) (hw : Walk A Q)
    (hX : ∀ x ∈ Q, x ∈ C.X)
    (hnot : ¬ ((∃ x ∈ Q.head?, x ∈ C.I j) ∧ (∃ y ∈ Q.getLast?, y ∈ C.I j))) :
    cnt (C.I j) Q ≤ L + 1 ∧ cnt (C.M j) Q ≤ L + 3 := by
  have hab := hC.ab j hj
  have haI := hC.aI j hj
  have hbI := hC.bI j hj
  have hI : cnt (C.I j) Q ≤ L + 1 := by
    rcases split2 Q (C.a j) (C.b j) hab with
      ⟨hp, hq⟩ | ⟨s, t, hQ, hq⟩ | ⟨s, t, hQ, hp⟩ | ⟨s, m, t, hQ⟩ | ⟨s, m, t, hQ⟩
    · have := seg_cnt_le hC hj (B := 0) hw hX
        (fun x hx => not_mem_pair (fun e => hp (e ▸ hx)) (fun e => hq (e ▸ hx))) (by
          intro hall hQ0; exfalso; apply hnot
          exact ⟨⟨_, List.head?_eq_some_head hQ0, hall _ (List.head_mem hQ0)⟩,
            ⟨_, List.getLast?_eq_some_getLast hQ0, hall _ (List.getLast_mem hQ0)⟩⟩)
      omega
    · obtain ⟨hws, hwt, hnds, hndt, hps, hpt, -, hjs, hjt, -, -⟩ := decomp1 hQ hnd hw
      subst hQ
      have hsX : ∀ x ∈ s, x ∈ C.X := fun x hx => hX x (by simp [hx])
      have htX : ∀ x ∈ t, x ∈ C.X := fun x hx => hX x (by simp [hx])
      have hgX : C.a j ∈ C.X := hX _ (by simp)
      have hs := seg_cnt_le hC hj (B := L) hws hsX
        (fun x hx => not_mem_pair (fun e => hps (e ▸ hx)) (fun e => hq (by simp [← e, hx]))) (fun hall hs0 => left_seg_le hC hj hL hnds hws hsX hall hs0 hgX haI (hjs hs0))
      have ht := seg_cnt_le hC hj (B := L) hwt htX
        (fun x hx => not_mem_pair (fun e => hpt (e ▸ hx)) (fun e => hq (by simp [← e, hx]))) (fun hall ht0 => right_seg_le hC hj hL hndt hwt htX hall ht0 hgX haI (hjt ht0))
      have hboth : ¬ (cnt (C.I j) s ≠ 0 ∧ cnt (C.I j) t ≠ 0) := by
        rintro ⟨h1, h2⟩
        obtain ⟨hs0, hsI⟩ := hs.2 h1
        obtain ⟨ht0, htI⟩ := ht.2 h2
        apply hnot
        refine ⟨⟨_, head?_left s _ hs0, hsI _ (List.head_mem hs0)⟩, ⟨_, ?_, htI _ (List.getLast_mem ht0)⟩⟩
        rw [show s ++ C.a j :: t = (s ++ [C.a j]) ++ t by simp]; exact getLast?_right _ t ht0
      simp only [cnt_append, cnt_cons, haI, ite_false, Nat.add_zero]
      omega
    · obtain ⟨hws, hwt, hnds, hndt, hps, hpt, -, hjs, hjt, -, -⟩ := decomp1 hQ hnd hw
      subst hQ
      have hsX : ∀ x ∈ s, x ∈ C.X := fun x hx => hX x (by simp [hx])
      have htX : ∀ x ∈ t, x ∈ C.X := fun x hx => hX x (by simp [hx])
      have hgX : C.b j ∈ C.X := hX _ (by simp)
      have hs := seg_cnt_le hC hj (B := L) hws hsX
        (fun x hx => not_mem_pair (fun e => hp (by simp [← e, hx])) (fun e => hps (e ▸ hx))) (fun hall hs0 => left_seg_le hC hj hL hnds hws hsX hall hs0 hgX hbI (hjs hs0))
      have ht := seg_cnt_le hC hj (B := L) hwt htX
        (fun x hx => not_mem_pair (fun e => hp (by simp [← e, hx])) (fun e => hpt (e ▸ hx))) (fun hall ht0 => right_seg_le hC hj hL hndt hwt htX hall ht0 hgX hbI (hjt ht0))
      have hboth : ¬ (cnt (C.I j) s ≠ 0 ∧ cnt (C.I j) t ≠ 0) := by
        rintro ⟨h1, h2⟩
        obtain ⟨hs0, hsI⟩ := hs.2 h1
        obtain ⟨ht0, htI⟩ := ht.2 h2
        apply hnot
        refine ⟨⟨_, head?_left s _ hs0, hsI _ (List.head_mem hs0)⟩, ⟨_, ?_, htI _ (List.getLast_mem ht0)⟩⟩
        rw [show s ++ C.b j :: t = (s ++ [C.b j]) ++ t by simp]; exact getLast?_right _ t ht0
      simp only [cnt_append, cnt_cons, hbI, ite_false, Nat.add_zero]
      omega
    · obtain ⟨hws, hwm, hwt, hnds, hndm, hndt, hps, hpm, hpt, hqs, hqm, hqt, -, hjs, hin, hout, hjt,
        -, -⟩ := decomp2 hQ hnd hw
      subst hQ
      have hsX : ∀ x ∈ s, x ∈ C.X := fun x hx => hX x (by simp [hx])
      have hmX : ∀ x ∈ m, x ∈ C.X := fun x hx => hX x (by simp [hx])
      have htX : ∀ x ∈ t, x ∈ C.X := fun x hx => hX x (by simp [hx])
      have hgX : C.a j ∈ C.X := hX _ (by simp)
      have hg'X : C.b j ∈ C.X := hX _ (by simp)
      have hs := seg_cnt_le hC hj (B := L) hws hsX
        (fun x hx => not_mem_pair (fun e => hps (e ▸ hx)) (fun e => hqs (e ▸ hx))) (fun hall hs0 => left_seg_le hC hj hL hnds hws hsX hall hs0 hgX haI (hjs hs0))
      have ht := seg_cnt_le hC hj (B := L) hwt htX
        (fun x hx => not_mem_pair (fun e => hpt (e ▸ hx)) (fun e => hqt (e ▸ hx))) (fun hall ht0 => right_seg_le hC hj hL hndt hwt htX hall ht0 hg'X hbI (hjt ht0))
      have hm := seg_cnt_le hC hj (B := 1) hwm hmX (fun x hx => not_mem_pair (fun e => hpm (e ▸ hx)) (fun e => hqm (e ▸ hx))) (by
        intro hall hm0
        have e1 := hC.inI j hj _ _ hgX (hmX _ (List.head_mem hm0)) haI (hall _ (List.head_mem hm0))
          (hin hm0)
        have e2 := hC.outI j hj _ _ (hmX _ (List.getLast_mem hm0)) hg'X (hall _ (List.getLast_mem hm0))
          hbI (hout hm0)
        have hhl : m.head hm0 = m.getLast hm0 := by
          rcases e1 with ⟨h1, e1⟩ | ⟨h1, e1⟩ <;> rcases e2 with ⟨e2, h2⟩ | ⟨e2, h2⟩
          all_goals first
            | (exfalso; exact hab h1) | (exfalso; exact hab h1.symm)
            | (exfalso; exact hab h2) | (exfalso; exact hab h2.symm) | (rw [e1, e2])
        exact (length_one_of_head_eq_last hndm hm0 hhl).le)
      have hboth : ¬ (cnt (C.I j) s ≠ 0 ∧ cnt (C.I j) t ≠ 0) := by
        rintro ⟨h1, h2⟩
        obtain ⟨hs0, hsI⟩ := hs.2 h1
        obtain ⟨ht0, htI⟩ := ht.2 h2
        apply hnot
        refine ⟨⟨_, head?_left s _ hs0, hsI _ (List.head_mem hs0)⟩, ⟨_, ?_, htI _ (List.getLast_mem ht0)⟩⟩
        rw [show s ++ C.a j :: (m ++ C.b j :: t) = (s ++ C.a j :: m ++ [C.b j]) ++ t by simp]
        exact getLast?_right _ t ht0
      simp only [cnt_append, cnt_cons, haI, hbI, ite_false, Nat.add_zero]
      omega
    · obtain ⟨hws, hwm, hwt, hnds, hndm, hndt, hps, hpm, hpt, hqs, hqm, hqt, -, hjs, hin, hout, hjt,
        -, -⟩ := decomp2 hQ hnd hw
      subst hQ
      have hsX : ∀ x ∈ s, x ∈ C.X := fun x hx => hX x (by simp [hx])
      have hmX : ∀ x ∈ m, x ∈ C.X := fun x hx => hX x (by simp [hx])
      have htX : ∀ x ∈ t, x ∈ C.X := fun x hx => hX x (by simp [hx])
      have hgX : C.b j ∈ C.X := hX _ (by simp)
      have hg'X : C.a j ∈ C.X := hX _ (by simp)
      have hs := seg_cnt_le hC hj (B := L) hws hsX
        (fun x hx => not_mem_pair (fun e => hqs (e ▸ hx)) (fun e => hps (e ▸ hx))) (fun hall hs0 => left_seg_le hC hj hL hnds hws hsX hall hs0 hgX hbI (hjs hs0))
      have ht := seg_cnt_le hC hj (B := L) hwt htX
        (fun x hx => not_mem_pair (fun e => hqt (e ▸ hx)) (fun e => hpt (e ▸ hx))) (fun hall ht0 => right_seg_le hC hj hL hndt hwt htX hall ht0 hg'X haI (hjt ht0))
      have hm := seg_cnt_le hC hj (B := 1) hwm hmX (fun x hx => not_mem_pair (fun e => hqm (e ▸ hx)) (fun e => hpm (e ▸ hx))) (by
        intro hall hm0
        have e1 := hC.inI j hj _ _ hgX (hmX _ (List.head_mem hm0)) hbI (hall _ (List.head_mem hm0))
          (hin hm0)
        have e2 := hC.outI j hj _ _ (hmX _ (List.getLast_mem hm0)) hg'X (hall _ (List.getLast_mem hm0))
          haI (hout hm0)
        have hhl : m.head hm0 = m.getLast hm0 := by
          rcases e1 with ⟨h1, e1⟩ | ⟨h1, e1⟩ <;> rcases e2 with ⟨e2, h2⟩ | ⟨e2, h2⟩
          all_goals first
            | (exfalso; exact hab h1) | (exfalso; exact hab h1.symm)
            | (exfalso; exact hab h2) | (exfalso; exact hab h2.symm) | (rw [e1, e2])
        exact (length_one_of_head_eq_last hndm hm0 hhl).le)
      have hboth : ¬ (cnt (C.I j) s ≠ 0 ∧ cnt (C.I j) t ≠ 0) := by
        rintro ⟨h1, h2⟩
        obtain ⟨hs0, hsI⟩ := hs.2 h1
        obtain ⟨ht0, htI⟩ := ht.2 h2
        apply hnot
        refine ⟨⟨_, head?_left s _ hs0, hsI _ (List.head_mem hs0)⟩, ⟨_, ?_, htI _ (List.getLast_mem ht0)⟩⟩
        rw [show s ++ C.b j :: (m ++ C.a j :: t) = (s ++ C.b j :: m ++ [C.a j]) ++ t by simp]
        exact getLast?_right _ t ht0
      simp only [cnt_append, cnt_cons, haI, hbI, ite_false, Nat.add_zero]
      omega
  refine ⟨hI, ?_⟩
  have h1 := cnt_insert_le (C.a j) (insert (C.b j) (C.I j)) Q hnd
  have h2 := cnt_insert_le (C.b j) (C.I j) Q hnd
  unfold ChainData.M
  split_ifs at h1 h2 <;> omega


/-- **N3(c).** A path with both ends in `I j` has at most `max R (M₂ + 1)` vertices. -/
theorem inside (hC : IsChain A C) {j : ℕ} (hj : j < C.K) {R Mm : ℕ}
    (hR : BoundR A (C.I j) R) (hM : BoundM A (C.I j) (C.c j) (C.w j) Mm)
    {Q : List ℕ} (hnd : Q.Nodup) (hw : Walk A Q) (hX : ∀ x ∈ Q, x ∈ C.X)
    (hh : ∀ x ∈ Q.head?, x ∈ C.I j) (hl : ∀ x ∈ Q.getLast?, x ∈ C.I j) :
    Q.length ≤ max R (Mm + 1) := by
  have hab := hC.ab j hj
  have haI := hC.aI j hj
  have hbI := hC.bI j hj
  have hS := portsI hC hj
  rcases split2 Q (C.a j) (C.b j) hab with
    ⟨hp, hq⟩ | ⟨s, t, hQ, hq⟩ | ⟨s, t, hQ, hp⟩ | ⟨s, m, t, hQ⟩ | ⟨s, m, t, hQ⟩
  · by_cases hQ0 : Q = []
    · subst hQ0; simp
    have hall := seg_in hS hw hX
      (fun x hx => not_mem_pair (fun e => hp (e ▸ hx)) (fun e => hq (e ▸ hx)))
      (List.head_mem hQ0) (hh _ (List.head?_eq_some_head hQ0))
    exact (hR Q hnd hw hall).trans (le_max_left _ _)
  · obtain ⟨hws, hwt, hnds, hndt, hps, hpt, hst, hjs, hjt, -, -⟩ := decomp1 hQ hnd hw
    subst hQ
    have hsX : ∀ x ∈ s, x ∈ C.X := fun x hx => hX x (by simp [hx])
    have htX : ∀ x ∈ t, x ∈ C.X := fun x hx => hX x (by simp [hx])
    have hgX : C.a j ∈ C.X := hX _ (by simp)
    have hs0 : s ≠ [] := by rintro rfl; exact haI (hh _ (by simp))
    have ht0 : t ≠ [] := by rintro rfl; exact haI (hl _ (by simp))
    have hsI := seg_in hS hws hsX (fun x hx => not_mem_pair (fun e => hps (e ▸ hx)) (fun e => hq (by simp [← e, hx]))) (List.head_mem hs0) (hh _ (head?_left s _ hs0))
    have htI := seg_in hS hwt htX (fun x hx => not_mem_pair (fun e => hpt (e ▸ hx)) (fun e => hq (by simp [← e, hx]))) (List.getLast_mem ht0)
      (hl _ (by rw [show s ++ C.a j :: t = (s ++ [C.a j]) ++ t by simp]; exact getLast?_right _ t ht0))
    have e1 := hC.outI j hj _ _ (hsX _ (List.getLast_mem hs0)) hgX (hsI _ (List.getLast_mem hs0)) haI
      (hjs hs0)
    have e2 := hC.inI j hj _ _ hgX (htX _ (List.head_mem ht0)) haI (htI _ (List.head_mem ht0)) (hjt ht0)
    have hlen : s.length + t.length ≤ Mm := by
      rcases e1 with ⟨e1, -⟩ | ⟨-, h⟩
      swap; · exact absurd h hab
      rcases e2 with ⟨-, e2⟩ | ⟨h, -⟩
      swap; · exact absurd h hab
      exact hM s t hnds hndt hws hwt hsI htI hst
        (Or.inr (by rw [List.getLast?_eq_some_getLast hs0, e1]))
        (Or.inl (by rw [List.head?_eq_some_head ht0, e2]))
    refine le_max_of_le_right ?_
    simp only [List.length_append, List.length_cons]
    omega
  · obtain ⟨hws, hwt, hnds, hndt, hps, hpt, hst, hjs, hjt, -, -⟩ := decomp1 hQ hnd hw
    subst hQ
    have hsX : ∀ x ∈ s, x ∈ C.X := fun x hx => hX x (by simp [hx])
    have htX : ∀ x ∈ t, x ∈ C.X := fun x hx => hX x (by simp [hx])
    have hgX : C.b j ∈ C.X := hX _ (by simp)
    have hs0 : s ≠ [] := by rintro rfl; exact hbI (hh _ (by simp))
    have ht0 : t ≠ [] := by rintro rfl; exact hbI (hl _ (by simp))
    have hsI := seg_in hS hws hsX (fun x hx => not_mem_pair (fun e => hp (by simp [← e, hx])) (fun e => hps (e ▸ hx))) (List.head_mem hs0) (hh _ (head?_left s _ hs0))
    have htI := seg_in hS hwt htX (fun x hx => not_mem_pair (fun e => hp (by simp [← e, hx])) (fun e => hpt (e ▸ hx))) (List.getLast_mem ht0)
      (hl _ (by rw [show s ++ C.b j :: t = (s ++ [C.b j]) ++ t by simp]; exact getLast?_right _ t ht0))
    have e1 := hC.outI j hj _ _ (hsX _ (List.getLast_mem hs0)) hgX (hsI _ (List.getLast_mem hs0)) hbI
      (hjs hs0)
    have e2 := hC.inI j hj _ _ hgX (htX _ (List.head_mem ht0)) hbI (htI _ (List.head_mem ht0)) (hjt ht0)
    have hlen : s.length + t.length ≤ Mm := by
      rcases e1 with ⟨-, h⟩ | ⟨e1, -⟩
      · exact absurd h.symm hab
      rcases e2 with ⟨h, -⟩ | ⟨-, e2⟩
      · exact absurd h.symm hab
      have := hM t s hndt hnds hwt hws htI hsI (fun x hx hxs => hst x hxs hx)
        (Or.inl (by rw [List.head?_eq_some_head ht0, e2]))
        (Or.inr (by rw [List.getLast?_eq_some_getLast hs0, e1]))
      omega
    refine le_max_of_le_right ?_
    simp only [List.length_append, List.length_cons]
    omega
  · obtain ⟨hws, hwm, hwt, hnds, hndm, hndt, hps, hpm, hpt, hqs, hqm, hqt, hst, hjs, -, -, hjt,
      -, -⟩ := decomp2 hQ hnd hw
    subst hQ
    have hsX : ∀ x ∈ s, x ∈ C.X := fun x hx => hX x (by simp [hx])
    have htX : ∀ x ∈ t, x ∈ C.X := fun x hx => hX x (by simp [hx])
    have hgX : C.a j ∈ C.X := hX _ (by simp)
    have hg'X : C.b j ∈ C.X := hX _ (by simp)
    have hs0 : s ≠ [] := by rintro rfl; exact haI (hh _ (by simp))
    have ht0 : t ≠ [] := by
      rintro rfl; apply hbI; apply hl
      rw [show s ++ C.a j :: (m ++ [C.b j]) = (s ++ C.a j :: m) ++ [C.b j] by simp]
      exact getLast?_right _ [C.b j] (by simp)
    have hsI := seg_in hS hws hsX (fun x hx => not_mem_pair (fun e => hps (e ▸ hx)) (fun e => hqs (e ▸ hx))) (List.head_mem hs0) (hh _ (head?_left s _ hs0))
    have htI := seg_in hS hwt htX (fun x hx => not_mem_pair (fun e => hpt (e ▸ hx)) (fun e => hqt (e ▸ hx))) (List.getLast_mem ht0)
      (hl _ (by
        rw [show s ++ C.a j :: (m ++ C.b j :: t) = (s ++ C.a j :: m ++ [C.b j]) ++ t by simp]
        exact getLast?_right _ t ht0))
    have e1 := hC.outI j hj _ _ (hsX _ (List.getLast_mem hs0)) hgX (hsI _ (List.getLast_mem hs0)) haI
      (hjs hs0)
    have e2 := hC.inI j hj _ _ hg'X (htX _ (List.head_mem ht0)) hbI (htI _ (List.head_mem ht0)) (hjt ht0)
    exfalso
    rcases e1 with ⟨e1, h1⟩ | ⟨e1, h1⟩ <;> rcases e2 with ⟨h2, e2⟩ | ⟨h2, e2⟩
    all_goals first
      | exact hab h1 | exact hab h1.symm | exact hab h2 | exact hab h2.symm
      | exact hst _ (List.getLast_mem hs0) (by rw [e1, ← e2]; exact List.head_mem ht0)
  · obtain ⟨hws, hwm, hwt, hnds, hndm, hndt, hps, hpm, hpt, hqs, hqm, hqt, hst, hjs, -, -, hjt,
      -, -⟩ := decomp2 hQ hnd hw
    subst hQ
    have hsX : ∀ x ∈ s, x ∈ C.X := fun x hx => hX x (by simp [hx])
    have htX : ∀ x ∈ t, x ∈ C.X := fun x hx => hX x (by simp [hx])
    have hgX : C.b j ∈ C.X := hX _ (by simp)
    have hg'X : C.a j ∈ C.X := hX _ (by simp)
    have hs0 : s ≠ [] := by rintro rfl; exact hbI (hh _ (by simp))
    have ht0 : t ≠ [] := by
      rintro rfl; apply haI; apply hl
      rw [show s ++ C.b j :: (m ++ [C.a j]) = (s ++ C.b j :: m) ++ [C.a j] by simp]
      exact getLast?_right _ [C.a j] (by simp)
    have hsI := seg_in hS hws hsX (fun x hx => not_mem_pair (fun e => hqs (e ▸ hx)) (fun e => hps (e ▸ hx))) (List.head_mem hs0) (hh _ (head?_left s _ hs0))
    have htI := seg_in hS hwt htX (fun x hx => not_mem_pair (fun e => hqt (e ▸ hx)) (fun e => hpt (e ▸ hx))) (List.getLast_mem ht0)
      (hl _ (by
        rw [show s ++ C.b j :: (m ++ C.a j :: t) = (s ++ C.b j :: m ++ [C.a j]) ++ t by simp]
        exact getLast?_right _ t ht0))
    have e1 := hC.outI j hj _ _ (hsX _ (List.getLast_mem hs0)) hgX (hsI _ (List.getLast_mem hs0)) hbI
      (hjs hs0)
    have e2 := hC.inI j hj _ _ hg'X (htX _ (List.head_mem ht0)) haI (htI _ (List.head_mem ht0)) (hjt ht0)
    exfalso
    rcases e1 with ⟨e1, h1⟩ | ⟨e1, h1⟩ <;> rcases e2 with ⟨h2, e2⟩ | ⟨h2, e2⟩
    all_goals first
      | exact hab h1 | exact hab h1.symm | exact hab h2 | exact hab h2.symm
      | exact hst _ (List.getLast_mem hs0) (by rw [e1, ← e2]; exact List.head_mem ht0)

end RhoMin
