import Definitions.Def_RhoMinK_Door
import Definitions.Def_RhoMinK_Block
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Infix
import Mathlib.Data.Fin.VecNotation

-- from RhoMinK.Support.GPath
namespace RhoMinK
variable {k : ℕ} {V W : Type*}
/-- `KAlt` for an arbitrary coloured adjacency `A`. -/
def GAlt (A : Fin k → V → V → Prop) : Option (Fin k) → List V → Prop
  | _, [] => True
  | _, [_] => True
  | p, u :: v :: l => ∃ c : Fin k, p ≠ some c ∧ A c u v ∧ GAlt A (some c) (v :: l)

/-- A PC path of the adjacency `A`. -/
def GPC (A : Fin k → V → V → Prop) (l : List V) : Prop := l.Nodup ∧ GAlt A none l

theorem galt_map {A : Fin k → V → V → Prop} {B : Fin k → W → W → Prop} (f : V → W)
    (hf : ∀ c x y, A c x y → B c (f x) (f y)) :
    ∀ (p : Option (Fin k)) (l : List V), GAlt A p l → GAlt B p (l.map f)
  | _, [], _ => trivial
  | _, [_], _ => trivial
  | _, _ :: _ :: _, ⟨c, hp, hc, h⟩ => ⟨c, hp, hf _ _ _ hc, galt_map f hf _ _ h⟩

theorem galt_none {A : Fin k → V → V → Prop} :
    ∀ {p : Option (Fin k)} {l : List V}, GAlt A p l → GAlt A none l
  | _, [], _ => trivial
  | _, [_], _ => trivial
  | _, _ :: _ :: _, ⟨c, _, hc, h⟩ => ⟨c, by simp, hc, h⟩

theorem galt_tail {A : Fin k → V → V → Prop} {p : Option (Fin k)} {x : V} :
    ∀ {l : List V}, GAlt A p (x :: l) → ∃ q, GAlt A q l
  | [], _ => ⟨none, trivial⟩
  | _ :: _, ⟨c, _, _, h⟩ => ⟨some c, h⟩

theorem galt_append_left {A : Fin k → V → V → Prop} :
    ∀ {p : Option (Fin k)} (l₁ l₂ : List V), GAlt A p (l₁ ++ l₂) → GAlt A p l₁
  | _, [], _, _ => trivial
  | _, [_], _, _ => trivial
  | _, _ :: _ :: l₁, l₂, ⟨c, hp, hc, h⟩ => ⟨c, hp, hc, galt_append_left (_ :: l₁) l₂ h⟩

/-- A suffix after a nonempty prefix is PC with the colour of the step before it. -/
theorem galt_append_right {A : Fin k → V → V → Prop} :
    ∀ {p : Option (Fin k)} (l₁ l₂ : List V), GAlt A p (l₁ ++ l₂) → ∃ q, GAlt A q l₂
  | p, [], _, h => ⟨p, h⟩
  | _, _ :: l₁, l₂, h => by
    obtain ⟨q, hq⟩ := galt_tail h
    exact galt_append_right l₁ l₂ hq

theorem galt_infix {A : Fin k → V → V → Prop} {p : Option (Fin k)} {l m : List V}
    (h : GAlt A p l) (hm : m <:+: l) : GAlt A none m := by
  obtain ⟨s, t, rfl⟩ := hm
  obtain ⟨q, hq⟩ := galt_append_right s (m ++ t) (by simpa [List.append_assoc] using h)
  exact galt_none (galt_append_left m t hq)

theorem gpc_infix {A : Fin k → V → V → Prop} {l m : List V} (h : GPC A l) (hm : m <:+: l) :
    GPC A m :=
  ⟨h.1.sublist hm.sublist, galt_infix h.2 hm⟩

theorem galt_chain {A : Fin k → V → V → Prop} :
    ∀ (p : Option (Fin k)) (l : List V), GAlt A p l → l.IsChain (fun u v => ∃ c, A c u v)
  | _, [], _ => List.IsChain.nil
  | _, [_], _ => List.IsChain.singleton _
  | _, _ :: _ :: _, ⟨c, _, hc, h⟩ => List.isChain_cons_cons.2 ⟨⟨c, hc⟩, galt_chain _ _ h⟩

section Block
variable (Adj : V → V → Prop) (inA : V → Bool) (κ₁ κ₂ : V)
theorem piece (hout : ∀ x y, Adj x y → inA x = true → inA y = false → x = κ₁ ∨ x = κ₂)
    (hin : ∀ x y, Adj x y → inA x = false → inA y = true → y = κ₁ ∨ y = κ₂) :
    ∀ Q : List V, Q.IsChain Adj → (∀ x ∈ Q, x ≠ κ₁ ∧ x ≠ κ₂) →
      (Q ≠ [] ∧ ∀ x ∈ Q, inA x = true) ∨ (∀ x ∈ Q, inA x = false)
  | [], _, _ => Or.inr (by simp)
  | [x], _, _ => by
    cases h : inA x
    · exact Or.inr (by simp [h])
    · exact Or.inl ⟨by simp, by simp [h]⟩
  | x :: y :: Q, hch, hc => by
    rw [List.isChain_cons_cons] at hch
    have ih := piece hout hin (y :: Q) hch.2 (fun z hz => hc z (List.mem_cons_of_mem _ hz))
    rcases ih with ⟨_, ih⟩ | ih
    · left
      refine ⟨by simp, ?_⟩
      intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · cases h : inA z
        · rcases hin z y hch.1 h (ih y (by simp)) with e | e
          · exact absurd e (hc y (by simp)).1
          · exact absurd e (hc y (by simp)).2
        · rfl
      · exact ih z hz
    · right
      intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · cases h : inA z
        · rfl
        · rcases hout z y hch.1 h (ih y (by simp)) with e | e
          · exact absurd e (hc z (by simp)).1
          · exact absurd e (hc z (by simp)).2
      · exact ih z hz

theorem countP_in {Q : List V} (h : ∀ x ∈ Q, inA x = true) : Q.countP inA = Q.length :=
  List.countP_eq_length.2 h

theorem countP_out {Q : List V} (h : ∀ x ∈ Q, inA x = false) : Q.countP inA = 0 :=
  List.countP_eq_zero.2 (by simpa using h)

/-- The outcome of the block count: `P` lies in the block, or it meets the block in at most `c`
vertices, or in at most `L + 1` with an end of `P` inside the block (not a corner), or in at most
`2L` with both ends inside. -/
def BOut (c L : ℕ) (P : List V) : Prop :=
  (∀ x ∈ P, inA x = true) ∨ P.countP inA ≤ c ∨
  (P.countP inA ≤ L + 1 ∧ ((∃ x ∈ P.head?, inA x = true ∧ x ≠ κ₁ ∧ x ≠ κ₂) ∨
    (∃ x ∈ P.getLast?, inA x = true ∧ x ≠ κ₁ ∧ x ≠ κ₂))) ∨
  (P.countP inA ≤ 2 * L ∧ (∃ x ∈ P.head?, inA x = true ∧ x ≠ κ₁ ∧ x ≠ κ₂) ∧
    (∃ x ∈ P.getLast?, inA x = true ∧ x ≠ κ₁ ∧ x ≠ κ₂))

variable {Adj inA κ₁ κ₂}
@[simp] theorem getLast?_cons_append_cons (x a : V) (l m : List V) :
    (x :: (l ++ a :: m)).getLast? = (a :: m).getLast? := by
  rw [← List.cons_append, List.getLast?_append, List.getLast?_cons, List.getLast?_cons]; rfl

theorem head_in {Q R : List V} (h : Q ≠ [] ∧ ∀ x ∈ Q, inA x = true)
    (hQ : ∀ x ∈ Q, x ≠ κ₁ ∧ x ≠ κ₂) :
    ∃ x ∈ (Q ++ R).head?, inA x = true ∧ x ≠ κ₁ ∧ x ≠ κ₂ := by
  obtain ⟨y, Q', rfl⟩ := List.exists_cons_of_ne_nil h.1
  exact ⟨y, by simp, h.2 y (by simp), hQ y (by simp)⟩

theorem last_in {Q R : List V} (h : Q ≠ [] ∧ ∀ x ∈ Q, inA x = true)
    (hQ : ∀ x ∈ Q, x ≠ κ₁ ∧ x ≠ κ₂) :
    ∃ x ∈ (R ++ Q).getLast?, inA x = true ∧ x ≠ κ₁ ∧ x ≠ κ₂ := by
  obtain ⟨y, hy⟩ : ∃ y, Q.getLast? = some y := Option.ne_none_iff_exists'.mp (by simpa using h.1)
  have hmem : y ∈ Q := List.mem_of_getLast? hy
  refine ⟨y, ?_, h.2 y hmem, hQ y hmem⟩
  rw [List.getLast?_append, hy]; rfl

variable (hout : ∀ x y, Adj x y → inA x = true → inA y = false → x = κ₁ ∨ x = κ₂)
  (hin : ∀ x y, Adj x y → inA x = false → inA y = true → y = κ₁ ∨ y = κ₂)
  {c L : ℕ} (hc2 : 2 ≤ c)
include hout hin hc2
theorem block_two {P : List V} (hch : P.IsChain Adj)
    {κ κ' : V} (hk : inA κ = true) (hk' : inA κ' = true)
    (hL : ∀ s Q t, s ++ Q ++ t = P → (∀ x ∈ Q, inA x = true) →
      ((∃ x ∈ Q.head?, x = κ₁ ∨ x = κ₂) ∨ (∃ x ∈ Q.getLast?, x = κ₁ ∨ x = κ₂)) → Q.length ≤ L)
    (hc : ∀ s Q t, s ++ Q ++ t = P → (∀ x ∈ Q, inA x = true) →
      (∃ x ∈ Q.head?, x = κ₁ ∨ x = κ₂) → (∃ x ∈ Q.getLast?, x = κ₁ ∨ x = κ₂) → Q.length ≤ c)
    (hkc : κ = κ₁ ∨ κ = κ₂) (hkc' : κ' = κ₁ ∨ κ' = κ₂)
    {Q1 Q2 Q3 : List V} (hP : P = Q1 ++ κ :: (Q2 ++ κ' :: Q3))
    (h1 : ∀ x ∈ Q1, x ≠ κ₁ ∧ x ≠ κ₂) (h2 : ∀ x ∈ Q2, x ≠ κ₁ ∧ x ≠ κ₂)
    (h3 : ∀ x ∈ Q3, x ≠ κ₁ ∧ x ≠ κ₂) : BOut inA κ₁ κ₂ c L P := by
  subst hP
  have c1 := piece Adj inA κ₁ κ₂ hout hin Q1 (hch.infix ⟨[], _, rfl⟩) h1
  have c2 := piece Adj inA κ₁ κ₂ hout hin Q2 (hch.infix ⟨Q1 ++ [κ], κ' :: Q3, by simp⟩) h2
  have c3 := piece Adj inA κ₁ κ₂ hout hin Q3 (hch.infix ⟨Q1 ++ κ :: Q2 ++ [κ'], [], by simp⟩) h3
  have hcnt : (Q1 ++ κ :: (Q2 ++ κ' :: Q3)).countP inA =
      Q1.countP inA + Q2.countP inA + Q3.countP inA + 2 := by
    simp [List.countP_append, hk, hk']; omega
  rw [BOut, hcnt]
  rcases c1 with c1 | c1 <;> rcases c2 with c2 | c2 <;> rcases c3 with c3 | c3
  · left; intro x hx; simp at hx
    rcases hx with hx | rfl | hx | rfl | hx
    · exact c1.2 x hx
    · exact hk
    · exact c2.2 x hx
    · exact hk'
    · exact c3.2 x hx
  · have := hL [] (Q1 ++ κ :: Q2 ++ [κ']) Q3 (by simp) (by
      intro x hx; simp at hx
      rcases hx with hx | rfl | hx | rfl
      · exact c1.2 x hx
      · exact hk
      · exact c2.2 x hx
      · exact hk') (Or.inr ⟨κ', by simp, hkc'⟩)
    simp at this
    rw [countP_in inA c1.2, countP_in inA c2.2, countP_out inA c3]
    right; right; left
    exact ⟨by omega, Or.inl (head_in c1 h1)⟩
  · have hA := hL [] (Q1 ++ [κ]) (Q2 ++ κ' :: Q3) (by simp) (by
      intro x hx; simp at hx
      rcases hx with hx | rfl
      · exact c1.2 x hx
      · exact hk) (Or.inr ⟨κ, by simp, hkc⟩)
    have hB := hL (Q1 ++ κ :: Q2) (κ' :: Q3) [] (by simp) (by
      intro x hx; simp at hx
      rcases hx with rfl | hx
      · exact hk'
      · exact c3.2 x hx) (Or.inl ⟨κ', by simp, hkc'⟩)
    simp at hA hB
    rw [countP_in inA c1.2, countP_out inA c2, countP_in inA c3.2]
    right; right; right
    refine ⟨by omega, head_in c1 h1, ?_⟩
    rw [show Q1 ++ κ :: (Q2 ++ κ' :: Q3) = (Q1 ++ κ :: Q2 ++ [κ']) ++ Q3 by simp]
    exact last_in c3 h3
  · have hA := hL [] (Q1 ++ [κ]) (Q2 ++ κ' :: Q3) (by simp) (by
      intro x hx; simp at hx
      rcases hx with hx | rfl
      · exact c1.2 x hx
      · exact hk) (Or.inr ⟨κ, by simp, hkc⟩)
    simp at hA
    rw [countP_in inA c1.2, countP_out inA c2, countP_out inA c3]
    right; right; left
    exact ⟨by omega, Or.inl (head_in c1 h1)⟩
  · have := hL Q1 (κ :: Q2 ++ κ' :: Q3) [] (by simp) (by
      intro x hx; simp at hx
      rcases hx with rfl | hx | rfl | hx
      · exact hk
      · exact c2.2 x hx
      · exact hk'
      · exact c3.2 x hx) (Or.inl ⟨κ, by simp, hkc⟩)
    simp at this
    rw [countP_out inA c1, countP_in inA c2.2, countP_in inA c3.2]
    right; right; left
    refine ⟨by omega, Or.inr ?_⟩
    rw [show Q1 ++ κ :: (Q2 ++ κ' :: Q3) = (Q1 ++ κ :: Q2 ++ [κ']) ++ Q3 by simp]
    exact last_in c3 h3
  · have := hc Q1 (κ :: Q2 ++ [κ']) Q3 (by simp) (by
      intro x hx; simp at hx
      rcases hx with rfl | hx | rfl
      · exact hk
      · exact c2.2 x hx
      · exact hk') ⟨κ, by simp, hkc⟩ ⟨κ', by simp, hkc'⟩
    simp at this
    rw [countP_out inA c1, countP_in inA c2.2, countP_out inA c3]
    right; left; omega
  · have hB := hL (Q1 ++ κ :: Q2) (κ' :: Q3) [] (by simp) (by
      intro x hx; simp at hx
      rcases hx with rfl | hx
      · exact hk'
      · exact c3.2 x hx) (Or.inl ⟨κ', by simp, hkc'⟩)
    simp at hB
    rw [countP_out inA c1, countP_out inA c2, countP_in inA c3.2]
    right; right; left
    refine ⟨by omega, Or.inr ?_⟩
    rw [show Q1 ++ κ :: (Q2 ++ κ' :: Q3) = (Q1 ++ κ :: Q2 ++ [κ']) ++ Q3 by simp]
    exact last_in c3 h3
  · rw [countP_out inA c1, countP_out inA c2, countP_out inA c3]
    right; left; omega

theorem block_one {P : List V} (hch : P.IsChain Adj)
    {κ : V} (hk : inA κ = true)
    (hL : ∀ s Q t, s ++ Q ++ t = P → (∀ x ∈ Q, inA x = true) →
      ((∃ x ∈ Q.head?, x = κ₁ ∨ x = κ₂) ∨ (∃ x ∈ Q.getLast?, x = κ₁ ∨ x = κ₂)) → Q.length ≤ L)
    (hkc : κ = κ₁ ∨ κ = κ₂)
    {Q1 Q2 : List V} (hP : P = Q1 ++ κ :: Q2)
    (h1 : ∀ x ∈ Q1, x ≠ κ₁ ∧ x ≠ κ₂) (h2 : ∀ x ∈ Q2, x ≠ κ₁ ∧ x ≠ κ₂) :
    BOut inA κ₁ κ₂ c L P := by
  subst hP
  have c1 := piece Adj inA κ₁ κ₂ hout hin Q1 (hch.infix ⟨[], _, rfl⟩) h1
  have c2 := piece Adj inA κ₁ κ₂ hout hin Q2 (hch.infix ⟨Q1 ++ [κ], [], by simp⟩) h2
  have hcnt : (Q1 ++ κ :: Q2).countP inA = Q1.countP inA + Q2.countP inA + 1 := by
    simp [List.countP_append, hk]; omega
  rw [BOut, hcnt]
  rcases c1 with c1 | c1 <;> rcases c2 with c2 | c2
  · left; intro x hx; simp at hx
    rcases hx with hx | rfl | hx
    · exact c1.2 x hx
    · exact hk
    · exact c2.2 x hx
  · have hA := hL [] (Q1 ++ [κ]) Q2 (by simp) (by
      intro x hx; simp at hx
      rcases hx with hx | rfl
      · exact c1.2 x hx
      · exact hk) (Or.inr ⟨κ, by simp, hkc⟩)
    simp at hA
    rw [countP_in inA c1.2, countP_out inA c2]
    right; right; left
    exact ⟨by omega, Or.inl (head_in c1 h1)⟩
  · have hB := hL Q1 (κ :: Q2) [] (by simp) (by
      intro x hx; simp at hx
      rcases hx with rfl | hx
      · exact hk
      · exact c2.2 x hx) (Or.inl ⟨κ, by simp, hkc⟩)
    simp at hB
    rw [countP_out inA c1, countP_in inA c2.2]
    right; right; left
    refine ⟨by omega, Or.inr ?_⟩
    rw [show Q1 ++ κ :: Q2 = (Q1 ++ [κ]) ++ Q2 by simp]
    exact last_in c2 h2
  · rw [countP_out inA c1, countP_out inA c2]
    right; left; omega

omit hout hin hc2 in
theorem nodup_mid {Q1 Q2 : List V} {a : V} (h : (Q1 ++ a :: Q2).Nodup) : a ∉ Q1 ∧ a ∉ Q2 := by
  rw [List.nodup_append] at h
  refine ⟨fun h' => ?_, (List.nodup_cons.1 h.2.1).1⟩
  exact h.2.2 a h' a (by simp) rfl

/-- **Lemma B** (generic): a path meets a block attached at two corners in at most `c` vertices,
or `L + 1` with one end inside, or `2L` with both ends inside, unless it lies in the block. -/
theorem block_count {P : List V} (hnd : P.Nodup) (hch : P.IsChain Adj) (hκ : κ₁ ≠ κ₂)
    (hk1 : inA κ₁ = true) (hk2 : inA κ₂ = true)
    (hL : ∀ s Q t, s ++ Q ++ t = P → (∀ x ∈ Q, inA x = true) →
      ((∃ x ∈ Q.head?, x = κ₁ ∨ x = κ₂) ∨ (∃ x ∈ Q.getLast?, x = κ₁ ∨ x = κ₂)) → Q.length ≤ L)
    (hc : ∀ s Q t, s ++ Q ++ t = P → (∀ x ∈ Q, inA x = true) →
      (∃ x ∈ Q.head?, x = κ₁ ∨ x = κ₂) → (∃ x ∈ Q.getLast?, x = κ₁ ∨ x = κ₂) → Q.length ≤ c) :
    BOut inA κ₁ κ₂ c L P := by
  have ne : ∀ {a x : V} {l : List V}, a ∉ l → x ∈ l → x ≠ a := fun h hx e => h (e ▸ hx)
  by_cases m1 : κ₁ ∈ P
  · obtain ⟨s, t, rfl⟩ := List.append_of_mem m1
    have n1 := nodup_mid hnd
    by_cases m2 : κ₂ ∈ s ++ κ₁ :: t
    · have m2' : κ₂ ∈ s ∨ κ₂ ∈ t := by
        simp at m2; rcases m2 with h | h | h
        · exact Or.inl h
        · exact absurd h.symm hκ
        · exact Or.inr h
      rcases m2' with m2' | m2'
      · obtain ⟨s1, s2, rfl⟩ := List.append_of_mem m2'
        have hP : s1 ++ κ₂ :: s2 ++ κ₁ :: t = s1 ++ κ₂ :: (s2 ++ κ₁ :: t) := by simp
        rw [hP] at hnd hch hL hc ⊢
        have n2 := nodup_mid hnd
        have n3 := nodup_mid (hnd.sublist (List.sublist_append_right s1 _)).of_cons
        refine block_two hout hin hc2 hch hk2 hk1 hL hc (Or.inr rfl) (Or.inl rfl) rfl ?_ ?_ ?_
        · intro x hx; exact ⟨ne n1.1 (List.mem_append_left _ hx), ne n2.1 hx⟩
        · intro x hx; exact ⟨ne n3.1 hx, ne n2.2 (List.mem_append_left _ hx)⟩
        · intro x hx; exact ⟨ne n3.2 hx, ne n2.2 (by simp [hx])⟩
      · obtain ⟨t1, t2, rfl⟩ := List.append_of_mem m2'
        have n3 := nodup_mid (hnd.sublist (List.sublist_append_right s _)).of_cons
        have n4 := nodup_mid (Q1 := s ++ κ₁ :: t1) (Q2 := t2) (a := κ₂) (by simpa using hnd)
        refine block_two hout hin hc2 hch hk1 hk2 hL hc (Or.inl rfl) (Or.inr rfl) rfl ?_ ?_ ?_
        · intro x hx; exact ⟨ne n1.1 hx, ne n4.1 (List.mem_append_left _ hx)⟩
        · intro x hx; exact ⟨ne n1.2 (List.mem_append_left _ hx), ne n3.1 hx⟩
        · intro x hx; exact ⟨ne n1.2 (by simp [hx]), ne n3.2 hx⟩
    · refine block_one hout hin hc2 hch hk1 hL (Or.inl rfl) rfl ?_ ?_
      · intro x hx; exact ⟨ne n1.1 hx, ne m2 (List.mem_append_left _ hx)⟩
      · intro x hx; exact ⟨ne n1.2 hx, ne m2 (by simp [hx])⟩
  · by_cases m2 : κ₂ ∈ P
    · obtain ⟨s, t, rfl⟩ := List.append_of_mem m2
      have n1 := nodup_mid hnd
      refine block_one hout hin hc2 hch hk2 hL (Or.inr rfl) rfl ?_ ?_
      · intro x hx; exact ⟨ne m1 (List.mem_append_left _ hx), ne n1.1 hx⟩
      · intro x hx; exact ⟨ne m1 (by simp [hx]), ne n1.2 hx⟩
    · rcases piece Adj inA κ₁ κ₂ hout hin P hch (fun x hx => ⟨ne m1 hx, ne m2 hx⟩) with h | h
      · exact Or.inl h.2
      · right; left; rw [countP_out inA h]; omega

end Block
end RhoMinK

-- from RhoMinK.Support.NPath
namespace RhoMinK
section Gen
variable {k : ℕ} {V : Type*}
theorem nalt_iff {j : ℕ} (A : Fin j → ℕ → ℕ → Prop) :
    ∀ (p : Option (Fin j)) (l : List ℕ), NAlt A p l ↔ GAlt A p l
  | _, [] => Iff.rfl
  | _, [_] => Iff.rfl
  | p, u :: v :: l => by
    simp only [NAlt, GAlt]
    exact exists_congr fun c => and_congr Iff.rfl (and_congr Iff.rfl (nalt_iff A _ _))

theorem npc_iff {j : ℕ} (A : Fin j → ℕ → ℕ → Prop) (l : List ℕ) : NPC A l ↔ GPC A l := by
  unfold NPC GPC; rw [nalt_iff]

theorem galt_mono_on {A B : Fin k → V → V → Prop} :
    ∀ {p : Option (Fin k)} {l : List V}, GAlt A p l →
      (∀ c x y, [x, y] <:+: l → A c x y → B c x y) → GAlt B p l
  | _, [], _, _ => trivial
  | _, [_], _, _ => trivial
  | _, x :: y :: l, ⟨c, hp, hc, h⟩, hAB =>
    ⟨c, hp, hAB c x y ⟨[], l, rfl⟩ hc,
      galt_mono_on h (fun c' a b hab h' => hAB c' a b (hab.trans (List.infix_cons (List.infix_refl _))) h')⟩

section Pairs
variable {α : Type*}
theorem singleton_prefix {b : α} {l : List α} (h : [b] <+: l) : l.head? = some b := by
  obtain ⟨t, rfl⟩ := h; rfl

theorem pair_infix_cons {a b x : α} {Y : List α} (h : [a, b] <:+: x :: Y) :
    (a = x ∧ Y.head? = some b) ∨ [a, b] <:+: Y := by
  rcases List.infix_cons_iff.1 h with h | h
  · left
    rw [List.cons_prefix_cons] at h
    exact ⟨h.1, singleton_prefix h.2⟩
  · exact Or.inr h

theorem pair_infix_append {a b : α} :
    ∀ {X Y : List α}, [a, b] <:+: X ++ Y →
      [a, b] <:+: X ∨ [a, b] <:+: Y ∨ (X.getLast? = some a ∧ Y.head? = some b)
  | [], Y, h => Or.inr (Or.inl (by simpa using h))
  | x :: X, Y, h => by
    rcases pair_infix_cons h with ⟨rfl, hb⟩ | h
    · cases X with
      | nil => exact Or.inr (Or.inr ⟨rfl, by simpa using hb⟩)
      | cons y X =>
        have hb' : y = b := by simpa using hb
        subst hb'
        exact Or.inl ⟨[], X, rfl⟩
    · rcases pair_infix_append h with h | h | ⟨h1, h2⟩
      · exact Or.inl (List.infix_cons h)
      · exact Or.inr (Or.inl h)
      · refine Or.inr (Or.inr ⟨?_, h2⟩)
        cases X with
        | nil => simp at h1
        | cons y X => rw [List.getLast?_cons_cons]; exact h1

theorem pair_infix_map {β : Type*} (f : α → β) {a b : β} :
    ∀ {L : List α}, [a, b] <:+: L.map f → ∃ x y, [x, y] <:+: L ∧ f x = a ∧ f y = b
  | [], h => by simpa using h.length_le
  | x :: L, h => by
    rw [List.map_cons] at h
    rcases pair_infix_cons h with ⟨rfl, hb⟩ | h
    · cases L with
      | nil => simp at hb
      | cons y L =>
        simp only [List.map_cons, List.head?_cons, Option.some_inj] at hb
        exact ⟨x, y, ⟨[], L, rfl⟩, rfl, hb⟩
    · obtain ⟨x', y', h1, h2, h3⟩ := pair_infix_map f h
      exact ⟨x', y', List.infix_cons h1, h2, h3⟩

theorem pair_mem {a b : α} {l : List α} (h : [a, b] <:+: l) : a ∈ l ∧ b ∈ l :=
  ⟨h.subset (by simp), h.subset (by simp)⟩

end Pairs
end Gen
end RhoMinK

-- from RhoMinK.Rows.Q_RM_K_8.Blocks
namespace RhoMinK
namespace DK
variable {k : ℕ}
theorem len_le_of_lt {l : List ℕ} {N : ℕ} (hnd : l.Nodup) (h : ∀ x ∈ l, x < N) : l.length ≤ N := by
  have := (hnd.subperm (fun x hx => List.mem_range.2 (h x hx))).length_le
  simpa using this

/-- A duplicate-free list of numbers `< N` that avoids an interval of `w` numbers has at most
`N − w` entries. -/
theorem len_le_gap {l : List ℕ} {N a w : ℕ} (hnd : l.Nodup) (haw : a + w ≤ N)
    (h : ∀ x ∈ l, x < N ∧ ¬ (a ≤ x ∧ x < a + w)) : l.length ≤ N - w := by
  have hm : (l.map fun x => if x < a then x else x - w).Nodup := by
    refine hnd.map_on ?_
    intro x hx y hy e
    have h1 := (h x hx).2; have h2 := (h y hy).2
    split_ifs at e <;> omega
  have := len_le_of_lt hm (N := N - w) (by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    have h1 := h x hx
    split_ifs <;> omega)
  simpa using this

theorem chain_rel {R : ℕ → ℕ → Prop} :
    ∀ {l : List ℕ}, l.IsChain R → 2 ≤ l.length → ∀ x ∈ l, ∃ y, R x y ∨ R y x
  | [], _, h, _, _ => by simp at h
  | [_], _, h, _, _ => by simp at h
  | [a, b], hc, _, x, hx => by
    rw [List.isChain_cons_cons] at hc
    simp at hx; rcases hx with rfl | rfl
    · exact ⟨b, Or.inl hc.1⟩
    · exact ⟨a, Or.inr hc.1⟩
  | a :: b :: c :: l, hc, _, x, hx => by
    rw [List.isChain_cons_cons] at hc
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨b, Or.inl hc.1⟩
    · exact chain_rel hc.2 (by simp) x hx

theorem flatMap_split (F : ℕ → List ℕ) (r : ℕ → ℕ) (X : List ℕ) (hF1 : F 1 = X) (hF2 : F 2 = [])
    (hF : ∀ w, w ≠ 1 → w ≠ 2 → F w = [r w]) :
    ∀ (pre post : List ℕ), (∀ w ∈ pre, w ≠ 1 ∧ w ≠ 2) → (∀ w ∈ post, w ≠ 1 ∧ w ≠ 2) →
      (pre ++ 1 :: 2 :: post).flatMap F = pre.map r ++ X ++ post.map r := by
  have hm : ∀ l : List ℕ, (∀ w ∈ l, w ≠ 1 ∧ w ≠ 2) → l.flatMap F = l.map r := by
    intro l hl
    induction l with
    | nil => rfl
    | cons w l ih =>
      rw [List.flatMap_cons, List.map_cons, hF w (hl w (by simp)).1 (hl w (by simp)).2,
        ih (fun x hx => hl x (by simp [hx]))]
      rfl
  intro pre post h1 h2
  rw [List.flatMap_append, List.flatMap_cons, List.flatMap_cons, hF1, hF2, hm pre h1, hm post h2]
  simp

theorem mem_path {B : Blk k} (hB : IsBlock B) (c : Fin k) {x : ℕ} : x ∈ B.path c ↔ x < B.size := by
  rw [(hB.2 c).1.mem_iff, List.mem_range]

theorem nodup_path {B : Blk k} (hB : IsBlock B) (c : Fin k) : (B.path c).Nodup :=
  (hB.2 c).1.nodup_iff.2 List.nodup_range

theorem ladj_symm {P : List ℕ} {a b : ℕ} (h : ladj P a b) : ladj P b a := h.symm

theorem blkAdj_symm {B : Blk k} {c : Fin k} {a b : ℕ} (h : blkAdj B c a b) : blkAdj B c b a :=
  ladj_symm h

theorem ladj_mem {P : List ℕ} {a b : ℕ} (h : ladj P a b) : a ∈ P ∧ b ∈ P := by
  rcases h with h | h
  · exact pair_mem h
  · exact (pair_mem h).symm

theorem blkAdj_lt {B : Blk k} (hB : IsBlock B) {c : Fin k} {a b : ℕ} (h : blkAdj B c a b) :
    a < B.size ∧ b < B.size :=
  ⟨(mem_path hB c).1 (ladj_mem h).1, (mem_path hB c).1 (ladj_mem h).2⟩

/-- The vertices of a PC path with at least two vertices are vertices of the block. -/
theorem elems_lt {B : Blk k} (hB : IsBlock B) {p : Option (Fin k)} {l : List ℕ}
    (h : NAlt (blkAdj B) p l) (h2 : 2 ≤ l.length) : ∀ x ∈ l, x < B.size := by
  rw [nalt_iff] at h
  intro x hx
  obtain ⟨y, ⟨c, hc⟩ | ⟨c, hc⟩⟩ := chain_rel (galt_chain _ _ h) h2 x hx
  · exact (blkAdj_lt hB hc).1
  · exact (blkAdj_lt hB hc).2

theorem isBlock_of {B : Blk k} (h2 : 2 ≤ B.size) (hnd : ∀ c, (B.path c).Nodup)
    (hmem : ∀ c x, x ∈ B.path c ↔ x < B.size) (hh : ∀ c, (B.path c).head? = some 0)
    (hl : ∀ c, (B.path c).getLast? = some (B.size - 1)) : IsBlock B :=
  ⟨h2, fun c => ⟨(List.perm_ext_iff_of_nodup (hnd c) List.nodup_range).2 (fun x => by
    rw [hmem, List.mem_range]), hh c, hl c⟩⟩

theorem door_split {D : Blk k} (hD : IsDoor D) (c : Fin k) :
    ∃ pre post, D.path c = pre ++ 1 :: 2 :: post ∧ pre.head? = some 0 ∧
      post.getLast? = some (D.size - 1) ∧ (∀ w ∈ pre, w ≠ 1 ∧ w ≠ 2) ∧
      (∀ w ∈ post, w ≠ 1 ∧ w ≠ 2) := by
  obtain ⟨-, h4, hB, -, hG1, -, -⟩ := hD
  obtain ⟨pre, post, hpp⟩ := hG1 c
  have e : pre ++ [1, 2] ++ post = pre ++ 1 :: 2 :: post := by simp
  rw [e] at hpp
  have hnd := nodup_path hB c
  rw [← hpp] at hnd
  have n1 := nodup_mid hnd
  have n2 := nodup_mid (Q1 := pre ++ [1]) (a := 2) (Q2 := post) (by simpa using hnd)
  refine ⟨pre, post, hpp.symm, ?_, ?_, ?_, ?_⟩
  · have hh := (hB.2 c).2.1
    rw [← hpp] at hh
    cases pre with
    | nil => simp at hh
    | cons a pre => simpa using hh
  · have hl := (hB.2 c).2.2
    rw [← hpp] at hl
    by_cases hp : post = []
    · subst hp; simp at hl; omega
    · rwa [show pre ++ 1 :: 2 :: post = (pre ++ [1, 2]) ++ post by simp,
        List.getLast?_append_of_ne_nil _ hp] at hl
  · intro w hw
    exact ⟨fun e => n1.1 (e ▸ hw), fun e => n2.1 (by rw [← e]; simp [hw])⟩
  · intro w hw
    exact ⟨fun e => n1.2 (by rw [← e]; simp [hw]), fun e => n2.2 (e ▸ hw)⟩

/-- The renaming of D's vertices outside the slot: `0` stays, `w ≥ 3` goes to `w + d`. -/
def ren (d w : ℕ) : ℕ := if w = 0 then 0 else w + d

theorem ren_inj {d a b : ℕ} (h : ren d a = ren d b) : a = b := by
  unfold ren at h; split_ifs at h <;> omega

section Split
variable {D : Blk k} (hD : IsDoor D) {c : Fin k} {pre post : List ℕ}
  (hpp : D.path c = pre ++ 1 :: 2 :: post) (hh : pre.head? = some 0)
  (hl : post.getLast? = some (D.size - 1)) (h1 : ∀ w ∈ pre, w ≠ 1 ∧ w ≠ 2)
  (h2 : ∀ w ∈ post, w ≠ 1 ∧ w ≠ 2) {d : ℕ} {X : List ℕ} (hX : X.Nodup)
  (hXm : ∀ x, x ∈ X ↔ 1 ≤ x ∧ x ≤ d + 2)
include hD hpp hh hl h1 h2 hX hXm
theorem split_block :
    (pre.map (ren d) ++ X ++ post.map (ren d)).Nodup ∧
    (∀ x, x ∈ pre.map (ren d) ++ X ++ post.map (ren d) ↔ x < D.size + d) ∧
    (pre.map (ren d) ++ X ++ post.map (ren d)).head? = some 0 ∧
    (pre.map (ren d) ++ X ++ post.map (ren d)).getLast? = some (D.size + d - 1) := by
  have hB := hD.2.2.1
  have h4 := hD.2.1
  have hnd := nodup_path hB c
  rw [hpp] at hnd
  have hmem : ∀ w, w ∈ D.path c ↔ w < D.size := fun w => mem_path hB c
  rw [hpp] at hmem
  have hpre : ∀ w ∈ pre, w < D.size := fun w hw => (hmem w).1 (by simp [hw])
  have hpost : ∀ w ∈ post, w < D.size := fun w hw => (hmem w).1 (by simp [hw])
  have hr : ∀ w ∈ pre ++ post, ren d w = 0 ∨ d + 3 ≤ ren d w := by
    intro w hw
    have : w ≠ 1 ∧ w ≠ 2 := by
      rcases List.mem_append.1 hw with hw | hw
      · exact h1 w hw
      · exact h2 w hw
    unfold ren; split_ifs <;> omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [List.nodup_append, List.nodup_append]
    have hpp' : (pre ++ post).Nodup := by
      have := hnd.sublist (List.Sublist.append (List.Sublist.refl pre)
        ((List.sublist_cons_self 2 post).trans (List.sublist_cons_self 1 _)))
      exact this
    rw [List.nodup_append] at hpp'
    refine ⟨⟨hpp'.1.map_on (fun a _ b _ e => ren_inj e), hX, ?_⟩,
      hpp'.2.1.map_on (fun a _ b _ e => ren_inj e), ?_⟩
    · intro a ha b hb e; subst e
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 ha
      have := hr w (by simp [hw]); have := (hXm _).1 hb; omega
    · intro a ha b hb e; subst e
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hb
      rcases List.mem_append.1 ha with ha | ha
      · obtain ⟨w', hw', e⟩ := List.mem_map.1 ha
        exact hpp'.2.2 w' hw' w hw (ren_inj e)
      · have := hr w (by simp [hw]); have := (hXm _).1 ha; omega
  · intro x
    simp only [List.mem_append, List.mem_map]
    constructor
    · rintro ((⟨w, hw, rfl⟩ | hx) | ⟨w, hw, rfl⟩)
      · have := hpre w hw; have := h1 w hw; unfold ren; split_ifs <;> omega
      · have := (hXm x).1 hx; omega
      · have := hpost w hw; have := h2 w hw; unfold ren; split_ifs <;> omega
    · intro hx
      by_cases h0 : x = 0
      · subst h0
        obtain ⟨a, pre', rfl⟩ : ∃ a pre', pre = a :: pre' := by
          cases pre with
          | nil => cases hh
          | cons a pre' => exact ⟨a, pre', rfl⟩
        simp at hh; subst hh
        exact Or.inl (Or.inl ⟨0, by simp, rfl⟩)
      by_cases hd : x ≤ d + 2
      · exact Or.inl (Or.inr ((hXm x).2 ⟨by omega, hd⟩))
      · have hw := (hmem (x - d)).2 (by omega)
        have hre : ren d (x - d) = x := by unfold ren; split_ifs <;> omega
        simp only [List.mem_append, List.mem_cons] at hw
        rcases hw with hw | hw | hw | hw
        · exact Or.inl (Or.inl ⟨x - d, hw, hre⟩)
        · omega
        · omega
        · exact Or.inr ⟨x - d, hw, hre⟩
  · cases pre with
    | nil => cases hh
    | cons a pre' =>
      simp at hh; subst hh
      simp [ren]
  · have hpn : post ≠ [] := by rintro rfl; cases hl
    rw [List.getLast?_append_of_ne_nil _ (by simpa using hpn), List.getLast?_map, hl]
    have : D.size - 1 ≠ 0 := by omega
    simp [ren, this]; omega

omit hD hX in
/-- The steps of `pre.map (ren d) ++ X ++ post.map (ren d)`. -/
theorem split_pair {x y : ℕ} (h : [x, y] <:+: pre.map (ren d) ++ X ++ post.map (ren d)) :
    [x, y] <:+: X ∨
    (∃ a b, [a, b] <:+: D.path c ∧ a ≠ 1 ∧ a ≠ 2 ∧ b ≠ 1 ∧ b ≠ 2 ∧ x = ren d a ∧ y = ren d b) ∨
    (∃ a, [a, 1] <:+: D.path c ∧ a ≠ 1 ∧ a ≠ 2 ∧ x = ren d a ∧ X.head? = some y) ∨
    (∃ a, [2, a] <:+: D.path c ∧ a ≠ 1 ∧ a ≠ 2 ∧ X.getLast? = some x ∧ y = ren d a) := by
  have hXn : X ≠ [] := fun e => by have := (hXm 1).2 ⟨le_rfl, by omega⟩; rw [e] at this; cases this
  have hin : ∀ {a b : ℕ}, [a, b] <:+: pre → [a, b] <:+: D.path c := fun h => by
    rw [hpp]; exact h.trans ⟨[], 1 :: 2 :: post, by simp⟩
  have hin' : ∀ {a b : ℕ}, [a, b] <:+: post → [a, b] <:+: D.path c := fun h => by
    rw [hpp]; exact h.trans ⟨pre ++ [1, 2], [], by simp⟩
  rcases pair_infix_append h with h | h | ⟨hx, hy⟩
  · rcases pair_infix_append h with h | h | ⟨hx, hy⟩
    · obtain ⟨a, b, hab, rfl, rfl⟩ := pair_infix_map _ h
      have := h1 a (pair_mem hab).1; have := h1 b (pair_mem hab).2
      exact Or.inr (Or.inl ⟨a, b, hin hab, by tauto, by tauto, by tauto, by tauto, rfl, rfl⟩)
    · exact Or.inl h
    · rw [List.getLast?_map] at hx
      obtain ⟨a, ha, rfl⟩ : ∃ a, pre.getLast? = some a ∧ ren d a = x := by
        cases e : pre.getLast? with
        | none => rw [e] at hx; cases hx
        | some a => rw [e] at hx; exact ⟨a, rfl, Option.some_inj.1 hx⟩
      have hpa : [a, 1] <:+: D.path c := by
        obtain ⟨pre', rfl⟩ : ∃ pre', pre = pre' ++ [a] := by
          obtain ⟨pre', e⟩ := List.getLast?_eq_some_iff.1 ha; exact ⟨pre', e⟩
        rw [hpp]; exact ⟨pre', 2 :: post, by simp⟩
      have := h1 a (List.mem_of_getLast? ha)
      exact Or.inr (Or.inr (Or.inl ⟨a, hpa, this.1, this.2, rfl, hy⟩))
  · obtain ⟨a, b, hab, rfl, rfl⟩ := pair_infix_map _ h
    have := h2 a (pair_mem hab).1; have := h2 b (pair_mem hab).2
    exact Or.inr (Or.inl ⟨a, b, hin' hab, by tauto, by tauto, by tauto, by tauto, rfl, rfl⟩)
  · rw [List.getLast?_append_of_ne_nil _ hXn] at hx
    rw [List.head?_map] at hy
    obtain ⟨a, ha, rfl⟩ : ∃ a, post.head? = some a ∧ ren d a = y := by
      cases e : post.head? with
      | none => rw [e] at hy; cases hy
      | some a => rw [e] at hy; exact ⟨a, rfl, Option.some_inj.1 hy⟩
    have hpa : [2, a] <:+: D.path c := by
      obtain ⟨post', rfl⟩ : ∃ post', post = a :: post' := by
        cases post with
        | nil => cases ha
        | cons b post' => simp at ha; subst ha; exact ⟨post', rfl⟩
      rw [hpp]; exact ⟨pre ++ [1], post', by simp⟩
    have := h2 a (List.mem_of_mem_head? ha)
    exact Or.inr (Or.inr (Or.inr ⟨a, hpa, this.1, this.2, hx, rfl⟩))

end Split
theorem subst_path {D B : Blk k} (hb : 2 ≤ B.size) {c : Fin k} {pre post : List ℕ}
    (hpp : D.path c = pre ++ 1 :: 2 :: post) (h1 : ∀ w ∈ pre, w ≠ 1 ∧ w ≠ 2)
    (h2 : ∀ w ∈ post, w ≠ 1 ∧ w ≠ 2) :
    (subst D B).path c =
      pre.map (ren (B.size - 2)) ++ (B.path c).map (· + 1) ++ post.map (ren (B.size - 2)) := by
  show (D.path c).flatMap _ = _
  rw [hpp]
  refine flatMap_split _ _ _ rfl rfl (fun w h1 h2 => ?_) pre post h1 h2
  simp only [h1, h2, if_false, ren]
  split_ifs <;> simp; omega

theorem subst_X {B : Blk k} (hB : IsBlock B) (c : Fin k) :
    ((B.path c).map (· + 1)).Nodup ∧ ∀ x, x ∈ (B.path c).map (· + 1) ↔ 1 ≤ x ∧ x ≤ B.size - 2 + 2 := by
  refine ⟨(nodup_path hB c).map (fun a b e => by simpa using e), fun x => ?_⟩
  simp only [List.mem_map, mem_path hB]
  have := hB.1
  constructor
  · rintro ⟨y, hy, rfl⟩; omega
  · intro hx; exact ⟨x - 1, by omega, by omega⟩

theorem subst_size (D B : Blk k) : (subst D B).size = D.size + B.size - 2 := rfl

theorem subst_isBlock {D B : Blk k} (hD : IsDoor D) (hB : IsBlock B) : IsBlock (subst D B) := by
  have hb := hB.1
  have h4 := hD.2.1
  have hsz : (subst D B).size = D.size + (B.size - 2) := by rw [subst_size]; omega
  have key : ∀ c, ((subst D B).path c).Nodup ∧ (∀ x, x ∈ (subst D B).path c ↔ x < (subst D B).size) ∧
      ((subst D B).path c).head? = some 0 ∧
      ((subst D B).path c).getLast? = some ((subst D B).size - 1) := by
    intro c
    obtain ⟨pre, post, hpp, hh, hl, h1, h2⟩ := door_split hD c
    rw [subst_path hb hpp h1 h2, hsz]
    exact split_block hD hpp hh hl h1 h2 (subst_X hB c).1 (subst_X hB c).2
  exact isBlock_of (by rw [hsz]; omega) (fun c => (key c).1) (fun c => (key c).2.1)
    (fun c => (key c).2.2.1) (fun c => (key c).2.2.2)

/-- The projection of D[B] to D: outer vertices back to their names, the corners `1`, `|B|` of
the inner block to the slot `1`, `2`. -/
def piS (b x : ℕ) : ℕ := if x = 0 then 0 else if x = 1 then 1 else if x ≤ b then 2 else x + 2 - b

/-- The edges of D[B]: an edge of B (shifted by one), or an edge of D between outer vertices
and corners, read through `piS`. -/
def SubE (D B : Blk k) (c : Fin k) (x y : ℕ) : Prop :=
  (1 ≤ x ∧ x ≤ B.size ∧ 1 ≤ y ∧ y ≤ B.size ∧ blkAdj B c (x - 1) (y - 1)) ∨
  (¬ (2 ≤ x ∧ x + 1 ≤ B.size) ∧ ¬ (2 ≤ y ∧ y + 1 ≤ B.size) ∧
    ¬ ((1 ≤ x ∧ x ≤ B.size) ∧ (1 ≤ y ∧ y ≤ B.size)) ∧ blkAdj D c (piS B.size x) (piS B.size y))

theorem subE_symm {D B : Blk k} {c : Fin k} {x y : ℕ} (h : SubE D B c x y) : SubE D B c y x := by
  rcases h with ⟨a1, a2, a3, a4, a5⟩ | ⟨a1, a2, a3, a4⟩
  · exact Or.inl ⟨a3, a4, a1, a2, blkAdj_symm a5⟩
  · exact Or.inr ⟨a2, a1, fun h => a3 ⟨h.2, h.1⟩, blkAdj_symm a4⟩

theorem ren_piS {b a : ℕ} (hb : 2 ≤ b) (ha : a ≠ 1 ∧ a ≠ 2) : piS b (ren (b - 2) a) = a := by
  unfold piS ren; split_ifs <;> omega

theorem subst_edge {D B : Blk k} (hD : IsDoor D) (hB : IsBlock B) {c : Fin k} {x y : ℕ}
    (h : blkAdj (subst D B) c x y) : SubE D B c x y := by
  have hb := hB.1
  obtain ⟨pre, post, hpp, hh, hl, h1, h2⟩ := door_split hD c
  have one : ∀ {x y : ℕ}, [x, y] <:+: (subst D B).path c → SubE D B c x y := by
    intro x y hxy
    rw [subst_path hb hpp h1 h2] at hxy
    rcases split_pair hpp hh hl h1 h2 (subst_X hB c).2 hxy with h | ⟨a, a', hab, ha1, ha2, hb1, hb2, rfl, rfl⟩ |
        ⟨a, hab, ha1, ha2, rfl, hy⟩ | ⟨a, hab, ha1, ha2, hx, rfl⟩
    · obtain ⟨a, a', hab, rfl, rfl⟩ := pair_infix_map _ h
      have m1 := (mem_path hB c).1 (pair_mem hab).1
      have m2 := (mem_path hB c).1 (pair_mem hab).2
      refine Or.inl ⟨by omega, by omega, by omega, by omega, ?_⟩
      simp only [Nat.add_sub_cancel]; exact Or.inl hab
    · refine Or.inr ⟨?_, ?_, ?_, ?_⟩
      · unfold ren; split_ifs <;> omega
      · unfold ren; split_ifs <;> omega
      · unfold ren; split_ifs <;> omega
      · rw [ren_piS hb ⟨ha1, ha2⟩, ren_piS hb ⟨hb1, hb2⟩]; exact Or.inl hab
    · have hy1 : y = 1 := by
        obtain ⟨z, t, ht⟩ : ∃ z t, B.path c = z :: t := by
          cases e : B.path c with
          | nil => have := (hB.2 c).2.1; rw [e] at this; cases this
          | cons z t => exact ⟨z, t, rfl⟩
        have := (hB.2 c).2.1; rw [ht] at this hy; simp at this hy; omega
      subst hy1
      refine Or.inr ⟨?_, by omega, ?_, ?_⟩
      · unfold ren; split_ifs <;> omega
      · unfold ren; split_ifs <;> omega
      · rw [ren_piS hb ⟨ha1, ha2⟩]; simp [piS]; exact Or.inl hab
    · have hxb : x = B.size := by
        rw [List.getLast?_map, (hB.2 c).2.2] at hx; simp at hx; omega
      subst hxb
      refine Or.inr ⟨by omega, ?_, ?_, ?_⟩
      · unfold ren; split_ifs <;> omega
      · unfold ren; split_ifs <;> omega
      · rw [ren_piS hb ⟨ha1, ha2⟩]
        have : piS B.size B.size = 2 := by unfold piS; split_ifs <;> omega
        rw [this]; exact Or.inl hab
  rcases h with h | h
  · exact one h
  · exact subE_symm (one h)

end DK
end RhoMinK

-- from RhoMinK.Rows.Q_RM_K_8.Bounds
namespace RhoMinK
namespace DK
variable {k : ℕ}
theorem head_mem {l : List ℕ} {x : ℕ} (h : l.head? = some x) : x ∈ l := List.mem_of_mem_head? h

theorem last_mem {l : List ℕ} {x : ℕ} (h : l.getLast? = some x) : x ∈ l := List.mem_of_getLast? h

section Sub
variable {D B : Blk k} (hD : IsDoor D) (hB : IsBlock B)
include hD hB
theorem sub_hout {x y : ℕ} (h : ∃ c, blkAdj (subst D B) c x y)
    (hx : decide (1 ≤ x ∧ x ≤ B.size) = true) (hy : decide (1 ≤ y ∧ y ≤ B.size) = false) :
    x = 1 ∨ x = B.size := by
  obtain ⟨c, h⟩ := h
  simp at hx hy
  rcases subst_edge hD hB h with h | ⟨h1, -, -, -⟩
  · have := hy h.2.2.1; omega
  · omega

theorem sub_hin {x y : ℕ} (h : ∃ c, blkAdj (subst D B) c x y)
    (hx : decide (1 ≤ x ∧ x ≤ B.size) = false) (hy : decide (1 ≤ y ∧ y ≤ B.size) = true) :
    y = 1 ∨ y = B.size := by
  obtain ⟨c, h⟩ := h
  simp at hx hy
  rcases subst_edge hD hB h with h | ⟨-, h1, -, -⟩
  · have := hx h.1; omega
  · omega

theorem sub_inner {p : Option (Fin k)} {Q : List ℕ} (hQ : ∀ x ∈ Q, 1 ≤ x ∧ x ≤ B.size)
    (h : GAlt (blkAdj (subst D B)) p Q) : GAlt (blkAdj B) p (Q.map (· - 1)) := by
  have h' : GAlt (fun c x y => blkAdj B c (x - 1) (y - 1)) p Q := by
    refine galt_mono_on h (fun c x y hxy hA => ?_)
    rcases subst_edge hD hB hA with h | ⟨-, -, h, -⟩
    · exact h.2.2.2.2
    · exact absurd ⟨hQ x (pair_mem hxy).1, hQ y (pair_mem hxy).2⟩ h
  exact galt_map (fun x => x - 1) (fun c x y h => h) p Q h'

theorem gpc_inner {Q : List ℕ} (hQ : ∀ x ∈ Q, 1 ≤ x ∧ x ≤ B.size)
    (h : GPC (blkAdj (subst D B)) Q) : GPC (blkAdj B) (Q.map (· - 1)) :=
  ⟨h.1.map_on (fun a ha b hb e => by have := hQ a ha; have := hQ b hb; omega),
    sub_inner hD hB hQ h.2⟩

omit hB in
theorem outside_count {P : List ℕ} (hnd : P.Nodup) (hb : 2 ≤ B.size)
    (hlt : ∀ x ∈ P, x < (subst D B).size) (hout : ∀ x ∈ P, ¬ (1 ≤ x ∧ x ≤ B.size)) :
    P.length ≤ D.size - 2 := by
  have h4 := hD.2.1
  have := len_le_gap hnd (a := 1) (w := B.size) (N := (subst D B).size)
    (by rw [subst_size]; omega) (fun x hx => ⟨hlt x hx, by have := hout x hx; omega⟩)
  rw [subst_size] at this; omega

omit hD hB in
theorem len_le_countP_add (p : ℕ → Bool) (l : List ℕ) {m : ℕ}
    (h : (l.filter (fun x => !p x)).length ≤ m) : l.length ≤ l.countP p + m := by
  have h1 := List.length_eq_countP_add_countP p (l := l)
  have h2 : l.countP (fun a => ¬p a) = (l.filter (fun x => !p x)).length := by
    rw [List.countP_eq_length_filter]; congr 1; apply List.filter_congr; intro x _; simp
  omega

/-- Lemma B (Support/GPath) for the inner block `{1, …, |B|}` of D[B], corners `1`, `|B|`. -/
theorem nest_out {L : ℕ} (hL : LLe B L) (hL2 : 2 ≤ L) {P : List ℕ}
    (hP : GPC (blkAdj (subst D B)) P) :
    BOut (fun x => decide (1 ≤ x ∧ x ≤ B.size)) 1 B.size L L P := by
  have hb := hB.1
  have key : ∀ Q : List ℕ, Q <:+: P → (∀ x ∈ Q, decide (1 ≤ x ∧ x ≤ B.size) = true) →
      ((∃ x ∈ Q.head?, x = 1 ∨ x = B.size) ∨ (∃ x ∈ Q.getLast?, x = 1 ∨ x = B.size)) →
      Q.length ≤ L := by
    intro Q hinf hQ hcorner
    have hQ' : GPC (blkAdj (subst D B)) Q := gpc_infix hP hinf
    have hin : ∀ x ∈ Q, 1 ≤ x ∧ x ≤ B.size := fun x hx => by simpa using hQ x hx
    have := hL _ ((npc_iff _ _).2 (gpc_inner hD hB hin hQ')) (by
      rcases hcorner with ⟨x, hx, rfl | rfl⟩ | ⟨x, hx, rfl | rfl⟩
      · left; simp [List.head?_map, Option.mem_def.1 hx]
      · right; right; left; simp [List.head?_map, Option.mem_def.1 hx]
      · right; left; simp [List.getLast?_map, Option.mem_def.1 hx]
      · right; right; right; simp [List.getLast?_map, Option.mem_def.1 hx])
    simpa using this
  exact block_count (Adj := fun x y => ∃ c, blkAdj (subst D B) c x y)
    (fun x y h hx hy => sub_hout hD hB h hx hy) (fun x y h hx hy => sub_hin hD hB h hx hy) hL2 hP.1
    (galt_chain _ _ hP.2) (by omega) (by simp; omega) (by simp; omega)
    (fun s Q t hst hQ hc => key Q ⟨s, t, hst⟩ hQ hc)
    (fun s Q t hst hQ h1 _ => key Q ⟨s, t, hst⟩ hQ (Or.inl h1))

theorem nest_count {P : List ℕ} (hP : GPC (blkAdj (subst D B)) P) (h2 : 2 ≤ P.length) :
    P.length ≤ P.countP (fun x => decide (1 ≤ x ∧ x ≤ B.size)) + (D.size - 2) := by
  have hlt := elems_lt (subst_isBlock hD hB) ((nalt_iff _ _ _).2 hP.2) h2
  refine len_le_countP_add _ P (outside_count hD (hP.1.filter _) hB.1
    (fun x hx => hlt x (List.mem_filter.1 hx).1) (fun x hx => ?_))
  have := (List.mem_filter.1 hx).2; simp at this; omega

/-- **Lemma NEST_k**, L: L(D[B]) ≤ L(B) + |D| − 1. -/
theorem nest_L {L : ℕ} (hL : LLe B L) (hL2 : 2 ≤ L) : LLe (subst D B) (L + D.size - 1) := by
  intro P hP hend
  rw [npc_iff] at hP
  have hb := hB.1; have h4 := hD.2.1
  by_cases h2 : 2 ≤ P.length
  swap
  · omega
  have hcnt := nest_count hD hB hP h2
  have hN : (subst D B).size - 1 = D.size + B.size - 3 := by rw [subst_size]; omega
  rw [hN] at hend
  have hout : ∀ x, (P.head? = some x ∨ P.getLast? = some x) → (x = 0 ∨ x = D.size + B.size - 3) →
      decide (1 ≤ x ∧ x ≤ B.size) = false := by
    intro x _ hx; simp; omega
  rcases nest_out hD hB hL hL2 hP with hall | hc | ⟨hc, -⟩ | ⟨-, ⟨x, hx, hxi, -⟩, ⟨y, hy, hyi, -⟩⟩
  · exfalso
    rcases hend with h | h | h | h
    · have := hall 0 (head_mem h); simp at this
    · have := hall 0 (last_mem h); simp at this
    · have := hall _ (head_mem h); simp at this; omega
    · have := hall _ (last_mem h); simp at this; omega
  · omega
  · omega
  · exfalso
    have hx' := Option.mem_def.1 hx; have hy' := Option.mem_def.1 hy
    rcases hend with h | h | h | h
    · rw [h] at hx'; cases hx'; simp at hxi
    · rw [h] at hy'; cases hy'; simp at hyi
    · rw [h] at hx'; cases hx'; simp at hxi; omega
    · rw [h] at hy'; cases hy'; simp at hyi; omega

/-- **Lemma NEST_k**, ρ: ρ(D[B]) ≤ max(ρ(B), 2L(B) + |D| − 2). -/
theorem nest_rho {L ρ : ℕ} (hL : LLe B L) (hL2 : 2 ≤ L) (hρ : RhoLe B ρ) :
    RhoLe (subst D B) (max ρ (2 * L + D.size - 2)) := by
  intro P hP
  rw [npc_iff] at hP
  have hb := hB.1; have h4 := hD.2.1
  by_cases h2 : 2 ≤ P.length
  swap
  · omega
  have hcnt := nest_count hD hB hP h2
  rcases nest_out hD hB hL hL2 hP with hall | hc | ⟨hc, -⟩ | ⟨hc, -⟩
  · have := hρ _ ((npc_iff _ _).2 (gpc_inner hD hB (fun x hx => by simpa using hall x hx) hP))
    simp only [List.length_map] at this; omega
  · omega
  · omega
  · omega

end Sub
end DK
end RhoMinK

open RhoMinK in
theorem solution (k : ℕ) (D B : Blk k) (hD : IsDoor D) (hB : IsBlock B) (L : ℕ)
    (hL : LLe B L) (hL2 : 2 ≤ L) :
    LLe (subst D B) (L + D.size - 1) ∧
    (∀ ρ : ℕ, RhoLe B ρ → RhoLe (subst D B) (max ρ (2 * L + D.size - 2))) :=
  ⟨DK.nest_L hD hB hL hL2, fun _ hρ => DK.nest_rho hD hB hL hL2 hρ⟩
