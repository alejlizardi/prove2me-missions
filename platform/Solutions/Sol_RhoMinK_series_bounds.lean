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

variable {Adj inA κ₁ κ₂}
@[simp] theorem getLast?_cons_append_cons (x a : V) (l m : List V) :
    (x :: (l ++ a :: m)).getLast? = (a :: m).getLast? := by
  rw [← List.cons_append, List.getLast?_append, List.getLast?_cons, List.getLast?_cons]; rfl

variable (hout : ∀ x y, Adj x y → inA x = true → inA y = false → x = κ₁ ∨ x = κ₂)
  (hin : ∀ x y, Adj x y → inA x = false → inA y = true → y = κ₁ ∨ y = κ₂)
  {c L : ℕ} (hc2 : 2 ≤ c)
include hout hin hc2
omit hout hin hc2 in
theorem nodup_mid {Q1 Q2 : List V} {a : V} (h : (Q1 ++ a :: Q2).Nodup) : a ∉ Q1 ∧ a ∉ Q2 := by
  rw [List.nodup_append] at h
  refine ⟨fun h' => ?_, (List.nodup_cons.1 h.2.1).1⟩
  exact h.2.2 a h' a (by simp) rfl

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

/-- PC with a colour `p` before the first step and a colour `q` after the last one. -/
def GE (A : Fin k → V → V → Prop) : Option (Fin k) → List V → Option (Fin k) → Prop
  | _, [], _ => True
  | p, [_], q => ∀ c, p = some c → q ≠ some c
  | p, x :: y :: l, q => ∃ c, p ≠ some c ∧ A c x y ∧ GE A (some c) (y :: l) q

theorem galt_iff_ge (A : Fin k → V → V → Prop) :
    ∀ (p : Option (Fin k)) (l : List V), GAlt A p l ↔ GE A p l none
  | _, [] => Iff.rfl
  | _, [_] => by simp [GAlt, GE]
  | p, x :: y :: l => by
    simp only [GAlt, GE]
    exact exists_congr fun c => and_congr Iff.rfl (and_congr Iff.rfl (galt_iff_ge A _ _))

theorem ge_snoc (A : Fin k → V → V → Prop) (x : V) :
    ∀ (y : V) (m : List V) (p q : Option (Fin k)),
      GE A p (y :: m ++ [x]) q ↔ ∃ c, GE A p (y :: m) (some c) ∧ A c ((y :: m).getLast (by simp)) x ∧
        q ≠ some c
  | y, [], p, q => by
    simp only [List.nil_append, List.cons_append, GE, List.getLast_singleton]
    constructor
    · rintro ⟨c, hp, hA, hq⟩
      exact ⟨c, fun c' e e' => hp (e.trans e'.symm), hA, hq c rfl⟩
    · rintro ⟨c, hp, hA, hq⟩
      refine ⟨c, fun e => ?_, hA, fun c' e' => ?_⟩
      · exact hp c e rfl
      · cases e'; exact hq
  | y, z :: m, p, q => by
    have ih := ge_snoc A x z m
    simp only [List.cons_append, GE] at ih ⊢
    constructor
    · rintro ⟨c, hp, hA, h⟩
      obtain ⟨d, h1, h2, h3⟩ := (ih _ _).1 h
      refine ⟨d, ⟨c, hp, hA, h1⟩, ?_, h3⟩
      rwa [List.getLast_cons (by simp)]
    · rintro ⟨d, ⟨c, hp, hA, h1⟩, h2, h3⟩
      refine ⟨c, hp, hA, (ih _ _).2 ⟨d, h1, ?_, h3⟩⟩
      rwa [List.getLast_cons (by simp)] at h2

theorem ge_reverse {A : Fin k → V → V → Prop} (hs : ∀ c x y, A c x y → A c y x) :
    ∀ (l : List V) (p q : Option (Fin k)), GE A p l q → GE A q l.reverse p
  | [], _, _, _ => trivial
  | [x], p, q, h => by
    simp only [List.reverse_singleton, GE] at h ⊢
    intro c hq hp; exact h c hp hq
  | x :: y :: l, p, q, ⟨c, hp, hA, h⟩ => by
    have ih := ge_reverse hs (y :: l) (some c) q h
    rw [List.reverse_cons]
    obtain ⟨z, m, hzm⟩ : ∃ z m, (y :: l).reverse = z :: m := by
      cases h : (y :: l).reverse with
      | nil => simp at h
      | cons z m => exact ⟨z, m, rfl⟩
    rw [hzm] at ih ⊢
    refine (ge_snoc A x z m q p).2 ⟨c, ih, ?_, hp⟩
    have : (z :: m).getLast (by simp) = y := by
      have h1 : (z :: m).getLast? = some y := by
        rw [← hzm, List.getLast?_reverse]; rfl
      rw [List.getLast?_eq_some_getLast (by simp)] at h1
      exact Option.some_inj.1 h1
    rw [this]; exact hs _ _ _ hA

theorem galt_reverse {A : Fin k → V → V → Prop} (hs : ∀ c x y, A c x y → A c y x) {l : List V}
    (h : GAlt A none l) : GAlt A none l.reverse := by
  rw [galt_iff_ge] at h ⊢
  have := ge_reverse hs l none none h
  exact this

theorem gpc_reverse {A : Fin k → V → V → Prop} (hs : ∀ c x y, A c x y → A c y x) {l : List V}
    (h : GPC A l) : GPC A l.reverse :=
  ⟨List.nodup_reverse.2 h.1, galt_reverse hs h.2⟩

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

theorem pair_ne {a b : α} {l : List α} (hnd : l.Nodup) (h : [a, b] <:+: l) : a ≠ b := by
  have := hnd.sublist h.sublist
  simpa using this

end Pairs
end Gen
end RhoMinK

-- from RhoMinK.Rows.Q_RM_K_8.Blocks
namespace RhoMinK
namespace DK
variable {k : ℕ}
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

theorem ladj_ne {P : List ℕ} (hP : P.Nodup) {a b : ℕ} (h : ladj P a b) : a ≠ b := by
  rcases h with h | h
  · exact pair_ne hP h
  · exact fun e => pair_ne hP h e.symm

theorem isBlock_of {B : Blk k} (h2 : 2 ≤ B.size) (hnd : ∀ c, (B.path c).Nodup)
    (hmem : ∀ c x, x ∈ B.path c ↔ x < B.size) (hh : ∀ c, (B.path c).head? = some 0)
    (hl : ∀ c, (B.path c).getLast? = some (B.size - 1)) : IsBlock B :=
  ⟨h2, fun c => ⟨(List.perm_ext_iff_of_nodup (hnd c) List.nodup_range).2 (fun x => by
    rw [hmem, List.mem_range]), hh c, hl c⟩⟩

theorem head_cons {B : Blk k} (hB : IsBlock B) (c : Fin k) : ∃ t, B.path c = 0 :: t := by
  cases e : B.path c with
  | nil => have := (hB.2 c).2.1; rw [e] at this; cases this
  | cons z t => have := (hB.2 c).2.1; rw [e] at this; simp at this; subst this; exact ⟨t, rfl⟩

theorem series_size (B₁ B₂ : Blk k) : (series B₁ B₂).size = B₁.size + B₂.size - 1 := rfl

theorem series_path {B₁ B₂ : Blk k} {c : Fin k} {t : List ℕ} (ht : B₂.path c = 0 :: t) :
    (series B₁ B₂).path c = B₁.path c ++ t.map (· + (B₁.size - 1)) := by
  show B₁.path c ++ ((B₂.path c).map _).tail = _
  rw [ht]; rfl

theorem series_isBlock {B₁ B₂ : Blk k} (h₁ : IsBlock B₁) (h₂ : IsBlock B₂) :
    IsBlock (series B₁ B₂) := by
  have a1 := h₁.1; have a2 := h₂.1
  refine isBlock_of (by rw [series_size]; omega) (fun c => ?_) (fun c x => ?_) (fun c => ?_) (fun c => ?_)
  all_goals obtain ⟨t, ht⟩ := head_cons h₂ c
  all_goals rw [series_path ht]
  all_goals have hn2 := nodup_path h₂ c
  all_goals rw [ht] at hn2
  all_goals have hm2 : ∀ y, y ∈ 0 :: t ↔ y < B₂.size := fun y => by rw [← ht]; exact mem_path h₂ c
  · rw [List.nodup_append]
    refine ⟨nodup_path h₁ c, (List.nodup_cons.1 hn2).2.map (fun a b e => by simpa using e), ?_⟩
    intro a ha b hb e; subst e
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hb
    have := (mem_path h₁ c).1 ha
    have : y ≠ 0 := fun e => (List.nodup_cons.1 hn2).1 (e ▸ hy)
    omega
  · rw [series_size, List.mem_append, mem_path h₁, List.mem_map]
    constructor
    · rintro (h | ⟨y, hy, rfl⟩)
      · omega
      · have := (hm2 y).1 (by simp [hy]); omega
    · intro hx
      by_cases hx1 : x < B₁.size
      · exact Or.inl hx1
      · right
        refine ⟨x - (B₁.size - 1), ?_, by omega⟩
        have := (hm2 (x - (B₁.size - 1))).2 (by omega)
        rcases List.mem_cons.1 this with h | h
        · omega
        · exact h
  · rw [List.head?_append, (h₁.2 c).2.1]; rfl
  · have htn : t ≠ [] := by
      rintro rfl
      have := (h₂.2 c).2.2; rw [ht] at this; simp at this; omega
    rw [List.getLast?_append_of_ne_nil _ (by simpa using htn), List.getLast?_map]
    have hl := (h₂.2 c).2.2
    rw [ht, List.getLast?_cons, List.getLast?_eq_some_getLast htn] at hl
    rw [List.getLast?_eq_some_getLast htn]
    simp at hl ⊢; rw [series_size]; omega

theorem series_edge {B₁ B₂ : Blk k} (h₁ : IsBlock B₁) (h₂ : IsBlock B₂) {c : Fin k} {x y : ℕ}
    (h : blkAdj (series B₁ B₂) c x y) :
    blkAdj B₁ c x y ∨ (B₁.size - 1 ≤ x ∧ B₁.size - 1 ≤ y ∧
      blkAdj B₂ c (x - (B₁.size - 1)) (y - (B₁.size - 1))) := by
  obtain ⟨t, ht⟩ := head_cons h₂ c
  have one : ∀ {x y : ℕ}, [x, y] <:+: (series B₁ B₂).path c → [x, y] <:+: B₁.path c ∨
      (B₁.size - 1 ≤ x ∧ B₁.size - 1 ≤ y ∧ [x - (B₁.size - 1), y - (B₁.size - 1)] <:+: B₂.path c) := by
    intro x y hxy
    rw [series_path ht] at hxy
    rcases pair_infix_append hxy with h | h | ⟨hx, hy⟩
    · exact Or.inl h
    · obtain ⟨a, b, hab, rfl, rfl⟩ := pair_infix_map _ h
      refine Or.inr ⟨by omega, by omega, ?_⟩
      simp only [Nat.add_sub_cancel]; rw [ht]; exact List.infix_cons hab
    · rw [(h₁.2 c).2.2] at hx
      obtain ⟨z, t', rfl⟩ : ∃ z t', t = z :: t' := by
        cases t with
        | nil => simp at hy
        | cons z t' => exact ⟨z, t', rfl⟩
      simp at hx hy
      subst hx; subst hy
      refine Or.inr ⟨le_rfl, by omega, ?_⟩
      simp only [Nat.sub_self, Nat.add_sub_cancel]
      rw [ht]; exact ⟨[], t', rfl⟩
  rcases h with h | h
  · rcases one h with h | ⟨a, b, h⟩
    · exact Or.inl (Or.inl h)
    · exact Or.inr ⟨a, b, Or.inl h⟩
  · rcases one h with h | ⟨a, b, h⟩
    · exact Or.inl (Or.inr h)
    · exact Or.inr ⟨b, a, Or.inr h⟩

end DK
end RhoMinK

-- from RhoMinK.Rows.Q_RM_K_8.Bounds
namespace RhoMinK
namespace DK
variable {k : ℕ}
theorem one_le_of_lle {B : Blk k} {L : ℕ} (h : LLe B L) : 1 ≤ L :=
  h [0] ⟨List.nodup_singleton 0, trivial⟩ (Or.inl rfl)

theorem head_mem {l : List ℕ} {x : ℕ} (h : l.head? = some x) : x ∈ l := List.mem_of_mem_head? h

theorem last_mem {l : List ℕ} {x : ℕ} (h : l.getLast? = some x) : x ∈ l := List.mem_of_getLast? h

section Ser
variable {B₁ B₂ : Blk k} (h₁ : IsBlock B₁) (h₂ : IsBlock B₂)
include h₁ h₂
theorem ser_left {p : Option (Fin k)} {Q : List ℕ} (hQ : ∀ x ∈ Q, x ≤ B₁.size - 1)
    (h : GAlt (blkAdj (series B₁ B₂)) p Q) : GAlt (blkAdj B₁) p Q := by
  refine galt_mono_on h (fun c x y hxy hA => ?_)
  rcases series_edge h₁ h₂ hA with h | ⟨-, -, h⟩
  · exact h
  · have hx := hQ x (pair_mem hxy).1; have hy := hQ y (pair_mem hxy).2
    have : x - (B₁.size - 1) = y - (B₁.size - 1) := by omega
    exact absurd this (ladj_ne (nodup_path h₂ c) h)

theorem ser_right {p : Option (Fin k)} {Q : List ℕ} (hQ : ∀ x ∈ Q, B₁.size - 1 ≤ x)
    (h : GAlt (blkAdj (series B₁ B₂)) p Q) :
    GAlt (blkAdj B₂) p (Q.map (· - (B₁.size - 1))) := by
  have h' : GAlt (fun c x y => blkAdj B₂ c (x - (B₁.size - 1)) (y - (B₁.size - 1))) p Q := by
    refine galt_mono_on h (fun c x y hxy hA => ?_)
    rcases series_edge h₁ h₂ hA with h | ⟨-, -, h⟩
    · have hx := hQ x (pair_mem hxy).1; have hy := hQ y (pair_mem hxy).2
      have := blkAdj_lt h₁ h
      have : x = y := by omega
      exact absurd this (ladj_ne (nodup_path h₁ c) h)
    · exact h
  exact galt_map (fun x => x - (B₁.size - 1)) (fun c x y h => h) p Q h'

theorem gpc_left {Q : List ℕ} (hQ : ∀ x ∈ Q, x ≤ B₁.size - 1)
    (h : GPC (blkAdj (series B₁ B₂)) Q) : GPC (blkAdj B₁) Q :=
  ⟨h.1, ser_left h₁ h₂ hQ h.2⟩

theorem gpc_right {Q : List ℕ} (hQ : ∀ x ∈ Q, B₁.size - 1 ≤ x)
    (h : GPC (blkAdj (series B₁ B₂)) Q) : GPC (blkAdj B₂) (Q.map (· - (B₁.size - 1))) :=
  ⟨h.1.map_on (fun a ha b hb e => by have := hQ a ha; have := hQ b hb; omega),
    ser_right h₁ h₂ hQ h.2⟩

theorem ser_split {P : List ℕ} {p : Option (Fin k)} (h : GAlt (blkAdj (series B₁ B₂)) p P)
    (hnd : P.Nodup) :
    (B₁.size - 1 ∉ P ∧ ((∀ x ∈ P, x < B₁.size - 1) ∨ (∀ x ∈ P, B₁.size - 1 < x))) ∨
    (∃ P₁ P₂, P = P₁ ++ (B₁.size - 1) :: P₂ ∧
      ((∀ x ∈ P₁, x < B₁.size - 1) ∨ (∀ x ∈ P₁, B₁.size - 1 < x)) ∧
      ((∀ x ∈ P₂, x < B₁.size - 1) ∨ (∀ x ∈ P₂, B₁.size - 1 < x))) := by
  set s := B₁.size - 1 with hs
  have hout : ∀ x y, (∃ c, blkAdj (series B₁ B₂) c x y) → decide (s ≤ x) = true →
      decide (s ≤ y) = false → x = s ∨ x = s := by
    rintro x y ⟨c, hc⟩ hx hy
    simp at hx hy
    rcases series_edge h₁ h₂ hc with h | ⟨-, h, -⟩
    · have := (blkAdj_lt h₁ h).1; left; omega
    · omega
  have hin : ∀ x y, (∃ c, blkAdj (series B₁ B₂) c x y) → decide (s ≤ x) = false →
      decide (s ≤ y) = true → y = s ∨ y = s := by
    rintro x y ⟨c, hc⟩ hx hy
    simp at hx hy
    rcases series_edge h₁ h₂ hc with h | ⟨h, -, -⟩
    · have := (blkAdj_lt h₁ h).2; left; omega
    · omega
  have side : ∀ Q : List ℕ, Q.IsChain (fun x y => ∃ c, blkAdj (series B₁ B₂) c x y) → s ∉ Q →
      (∀ x ∈ Q, x < s) ∨ (∀ x ∈ Q, s < x) := by
    intro Q hQ hsQ
    have hne : ∀ x ∈ Q, x ≠ s := fun x hx e => hsQ (e ▸ hx)
    rcases piece _ (fun x => decide (s ≤ x)) s s hout hin Q hQ (fun x hx => ⟨hne x hx, hne x hx⟩)
      with ⟨-, h⟩ | h
    · right; intro x hx; have := h x hx; have := hne x hx; simp at *; omega
    · left; intro x hx; have := h x hx; simp at this; exact this
  have hch := galt_chain _ _ h
  by_cases hsP : s ∈ P
  · right
    obtain ⟨P₁, P₂, rfl⟩ := List.append_of_mem hsP
    have n := nodup_mid hnd
    exact ⟨P₁, P₂, rfl, side P₁ (hch.infix ⟨[], s :: P₂, by simp⟩) n.1,
      side P₂ (hch.infix ⟨P₁ ++ [s], [], by simp⟩) n.2⟩
  · exact Or.inl ⟨hsP, side P hch hsP⟩

omit h₁ h₂ in
theorem len_split (P₁ P₂ : List ℕ) (s : ℕ) :
    (P₁ ++ s :: P₂).length + 1 = (P₁ ++ [s]).length + (s :: P₂).length := by simp; omega

/-- **Lemma SER**, c′. -/
theorem ser_cp {a b : ℕ} (ha : CPLe B₁ a) (hb : CLe B₂ b) : CPLe (series B₁ B₂) (a + b - 1) := by
  intro P hnd ⟨c0, hc0, hP⟩ hh hl
  rw [nalt_iff] at hP
  have a1 := h₁.1; have a2 := h₂.1
  rw [series_size] at hl
  rcases ser_split h₁ h₂ hP hnd with ⟨-, hs | hs⟩ | ⟨P₁, P₂, rfl, hs1, hs2⟩
  · have := hs _ (last_mem hl); omega
  · have := hs _ (head_mem hh); omega
  · have hP1 : P₁ ≠ [] := by
      rintro rfl
      simp at hh
      omega
    have hl' : ((B₁.size - 1) :: P₂).getLast? = some (B₁.size + B₂.size - 1 - 1) := by
      rwa [List.getLast?_append_of_ne_nil _ (by simp)] at hl
    have hh' : P₁.head? = some 0 := by
      rw [List.head?_append] at hh
      obtain ⟨z, t, rfl⟩ := List.exists_cons_of_ne_nil hP1; simpa using hh
    have hs1' : ∀ x ∈ P₁, x < B₁.size - 1 := by
      rcases hs1 with hs1 | hs1
      · exact hs1
      · have := hs1 0 (head_mem hh'); omega
    have hs2' : ∀ x ∈ P₂, B₁.size - 1 < x := by
      rcases hs2 with hs2 | hs2
      · have hP2 : P₂ ≠ [] := by rintro rfl; simp at hl'; omega
        rw [List.getLast?_cons, List.getLast?_eq_some_getLast hP2] at hl'
        have := hs2 _ (List.getLast_mem hP2); simp at hl'; omega
      · exact hs2
    have e : P₁ ++ (B₁.size - 1) :: P₂ = (P₁ ++ [B₁.size - 1]) ++ P₂ := by simp
    have g1 := galt_append_left _ _ (e ▸ hP)
    obtain ⟨q, g2⟩ := galt_append_right P₁ _ hP
    have b1 := ha (P₁ ++ [B₁.size - 1]) (hnd.sublist (e ▸ List.sublist_append_left _ _))
      ⟨c0, hc0, (nalt_iff _ _ _).2 (ser_left h₁ h₂ (by
        intro x hx; simp at hx; rcases hx with hx | rfl
        · have := hs1' x hx; omega
        · exact le_rfl) g1)⟩
      (by rw [List.head?_append, hh']; rfl) (by simp)
    have b2 := hb (((B₁.size - 1) :: P₂).map (· - (B₁.size - 1)))
      ((npc_iff _ _).2 (gpc_right h₁ h₂ (by
        intro x hx; simp at hx; rcases hx with rfl | hx
        · exact le_rfl
        · exact (hs2' x hx).le) ⟨hnd.sublist (List.sublist_append_right _ _), galt_none g2⟩))
      (by simp) (by rw [List.getLast?_map, hl']; simp; omega)
    have := len_split P₁ P₂ (B₁.size - 1)
    simp only [List.length_map] at b2
    omega

omit h₁ h₂ in
theorem le_snoc {A : List ℕ} {s : ℕ} (h : ∀ x ∈ A, x < s) : ∀ x ∈ A ++ [s], x ≤ s := by
  intro x hx; rcases List.mem_append.1 hx with hx | hx
  · exact (h x hx).le
  · simp at hx; omega

omit h₁ h₂ in
theorem ge_snoc {A : List ℕ} {s : ℕ} (h : ∀ x ∈ A, s < x) : ∀ x ∈ A ++ [s], s ≤ x := by
  intro x hx; rcases List.mem_append.1 hx with hx | hx
  · exact (h x hx).le
  · simp at hx; omega

omit h₁ h₂ in
theorem le_cons {A : List ℕ} {s : ℕ} (h : ∀ x ∈ A, x < s) : ∀ x ∈ s :: A, x ≤ s := by
  intro x hx; rcases List.mem_cons.1 hx with rfl | hx
  · exact le_rfl
  · exact (h x hx).le

omit h₁ h₂ in
theorem ge_cons {A : List ℕ} {s : ℕ} (h : ∀ x ∈ A, s < x) : ∀ x ∈ s :: A, s ≤ x := by
  intro x hx; rcases List.mem_cons.1 hx with rfl | hx
  · exact le_rfl
  · exact (h x hx).le

omit h₁ h₂ in
theorem le_app {A B : List ℕ} {s : ℕ} (h : ∀ x ∈ A, x < s) (h' : ∀ x ∈ B, x < s) :
    ∀ x ∈ A ++ s :: B, x ≤ s := by
  intro x hx; rcases List.mem_append.1 hx with hx | hx
  · exact (h x hx).le
  · exact le_cons h' x hx

omit h₁ h₂ in
theorem ge_app {A B : List ℕ} {s : ℕ} (h : ∀ x ∈ A, s < x) (h' : ∀ x ∈ B, s < x) :
    ∀ x ∈ A ++ s :: B, s ≤ x := by
  intro x hx; rcases List.mem_append.1 hx with hx | hx
  · exact (h x hx).le
  · exact ge_cons h' x hx

/-- **Lemma SER**, L. -/
theorem ser_L {c₁ c₂ L₁ L₂ : ℕ} (hc₁ : CLe B₁ c₁) (hc₂ : CLe B₂ c₂) (hL₁ : LLe B₁ L₁)
    (hL₂ : LLe B₂ L₂) :
    LLe (series B₁ B₂) (max (max L₁ L₂) (max (c₁ + L₂ - 1) (c₂ + L₁ - 1))) := by
  have a1 := h₁.1; have a2 := h₂.1
  have o1 := one_le_of_lle hL₁
  have hsz : (series B₁ B₂).size - 1 = (B₁.size - 1) + (B₂.size - 1) := by rw [series_size]; omega
  have symm := fun (c : Fin k) (x y : ℕ) (h : blkAdj B₂ c x y) => blkAdj_symm h
  have aux : ∀ P, GPC (blkAdj (series B₁ B₂)) P →
      (P.head? = some 0 ∨ P.head? = some ((B₁.size - 1) + (B₂.size - 1))) →
      P.length ≤ max (max L₁ L₂) (max (c₁ + L₂ - 1) (c₂ + L₁ - 1)) := by
    intro P hP hh
    rcases ser_split h₁ h₂ hP.2 hP.1 with ⟨-, hs | hs⟩ | ⟨P₁, P₂, rfl, hs1, hs2⟩
    · have hh0 : P.head? = some 0 := by
        rcases hh with hh | hh
        · exact hh
        · have := hs _ (head_mem hh); omega
      have := hL₁ P ((npc_iff _ _).2 (gpc_left h₁ h₂ (fun x hx => (hs x hx).le) hP)) (Or.inl hh0)
      omega
    · have hh0 : P.head? = some ((B₁.size - 1) + (B₂.size - 1)) := by
        rcases hh with hh | hh
        · have := hs _ (head_mem hh); omega
        · exact hh
      have := hL₂ _ ((npc_iff _ _).2 (gpc_right h₁ h₂ (fun x hx => (hs x hx).le) hP))
        (Or.inr (Or.inr (Or.inl (by rw [List.head?_map, hh0]; simp))))
      simp only [List.length_map] at this; omega
    · have hP1 : P₁ ≠ [] := by
        rintro rfl
        simp at hh
        omega
      obtain ⟨z, P₁', rfl⟩ := List.exists_cons_of_ne_nil hP1
      have hz : z = 0 ∨ z = (B₁.size - 1) + (B₂.size - 1) := by simpa using hh
      have hsub1 : GPC (blkAdj (series B₁ B₂)) (z :: P₁' ++ [B₁.size - 1]) :=
        gpc_infix hP ⟨[], P₂, by simp⟩
      have hsub2 : GPC (blkAdj (series B₁ B₂)) ((B₁.size - 1) :: P₂) :=
        gpc_infix hP ⟨z :: P₁', [], by simp⟩
      have hlen := len_split (z :: P₁') P₂ (B₁.size - 1)
      rcases hz with rfl | rfl
      · have hs1' : ∀ x ∈ 0 :: P₁', x < B₁.size - 1 := by
          rcases hs1 with hs1 | hs1
          · exact hs1
          · have := hs1 0 (by simp); omega
        rcases hs2 with hs2 | hs2
        · have := hL₁ _ ((npc_iff _ _).2 (gpc_left h₁ h₂ (le_app hs1' hs2) hP)) (Or.inl rfl)
          omega
        · have b1 := hc₁ _ ((npc_iff _ _).2 (gpc_left h₁ h₂ (le_snoc hs1') hsub1)) rfl (by simp)
          have b2 := hL₂ _ ((npc_iff _ _).2 (gpc_right h₁ h₂ (ge_cons hs2) hsub2))
            (Or.inl (by simp))
          simp only [List.length_map] at b2; omega
      · have hs1' : ∀ x ∈ ((B₁.size - 1) + (B₂.size - 1)) :: P₁', B₁.size - 1 < x := by
          rcases hs1 with hs1 | hs1
          · have := hs1 _ (List.mem_cons_self); omega
          · exact hs1
        rcases hs2 with hs2 | hs2
        · have b1 := hc₂ _ ((npc_iff _ _).2 (gpc_reverse symm
            (gpc_right h₁ h₂ (ge_snoc hs1') hsub1)))
            (by rw [List.head?_reverse, List.getLast?_map]; simp)
            (by rw [List.getLast?_reverse, List.head?_map]; simp)
          have b2 := hL₁ _ ((npc_iff _ _).2 (gpc_left h₁ h₂ (le_cons hs2) hsub2))
            (Or.inr (Or.inr (Or.inl (by simp))))
          simp only [List.length_reverse, List.length_map] at b1; omega
        · have := hL₂ _ ((npc_iff _ _).2 (gpc_right h₁ h₂ (ge_app hs1' hs2) hP))
            (Or.inr (Or.inr (Or.inl (by simp))))
          simp only [List.length_map] at this; omega
  intro P hP hend
  rw [npc_iff] at hP
  have hrev := gpc_reverse (A := blkAdj (series B₁ B₂)) (fun c x y h => blkAdj_symm h) hP
  rw [hsz] at hend
  rcases hend with h | h | h | h
  · exact aux P hP (Or.inl h)
  · simpa using aux P.reverse hrev (Or.inl (by rw [List.head?_reverse]; exact h))
  · exact aux P hP (Or.inr h)
  · simpa using aux P.reverse hrev (Or.inr (by rw [List.head?_reverse]; exact h))

/-- **Lemma SER**, ρ. -/
theorem ser_rho {ρ₁ ρ₂ L₁ L₂ : ℕ} (hr₁ : RhoLe B₁ ρ₁) (hr₂ : RhoLe B₂ ρ₂) (hL₁ : LLe B₁ L₁)
    (hL₂ : LLe B₂ L₂) : RhoLe (series B₁ B₂) (max (max ρ₁ ρ₂) (L₁ + L₂ - 1)) := by
  intro P hP
  rw [npc_iff] at hP
  rcases ser_split h₁ h₂ hP.2 hP.1 with ⟨-, hs | hs⟩ | ⟨P₁, P₂, rfl, hs1, hs2⟩
  · have := hr₁ P ((npc_iff _ _).2 (gpc_left h₁ h₂ (fun x hx => (hs x hx).le) hP)); omega
  · have := hr₂ _ ((npc_iff _ _).2 (gpc_right h₁ h₂ (fun x hx => (hs x hx).le) hP))
    simp only [List.length_map] at this; omega
  · have hsub1 : GPC (blkAdj (series B₁ B₂)) (P₁ ++ [B₁.size - 1]) :=
      gpc_infix hP ⟨[], P₂, by simp⟩
    have hsub2 : GPC (blkAdj (series B₁ B₂)) ((B₁.size - 1) :: P₂) :=
      gpc_infix hP ⟨P₁, [], by simp⟩
    have hlen := len_split P₁ P₂ (B₁.size - 1)
    have a1 := h₁.1
    rcases hs1 with hs1 | hs1 <;> rcases hs2 with hs2 | hs2
    · have := hr₁ _ ((npc_iff _ _).2 (gpc_left h₁ h₂ (le_app hs1 hs2) hP)); omega
    · have b1 := hL₁ _ ((npc_iff _ _).2 (gpc_left h₁ h₂ (le_snoc hs1) hsub1))
        (Or.inr (Or.inr (Or.inr (by simp))))
      have b2 := hL₂ _ ((npc_iff _ _).2 (gpc_right h₁ h₂ (ge_cons hs2) hsub2)) (Or.inl (by simp))
      simp only [List.length_map] at b2; omega
    · have b1 := hL₂ _ ((npc_iff _ _).2 (gpc_right h₁ h₂ (ge_snoc hs1) hsub1))
        (Or.inr (Or.inl (by simp)))
      have b2 := hL₁ _ ((npc_iff _ _).2 (gpc_left h₁ h₂ (le_cons hs2) hsub2))
        (Or.inr (Or.inr (Or.inl (by simp))))
      simp only [List.length_map] at b1; omega
    · have := hr₂ _ ((npc_iff _ _).2 (gpc_right h₁ h₂ (ge_app hs1 hs2) hP))
      simp only [List.length_map] at this; omega

end Ser
end DK
end RhoMinK

open RhoMinK in
theorem solution (k : ℕ) (B₁ B₂ : Blk k) (h₁ : IsBlock B₁) (h₂ : IsBlock B₂) :
    IsBlock (series B₁ B₂) ∧
    (∀ a b : ℕ, CPLe B₁ a → CLe B₂ b → CPLe (series B₁ B₂) (a + b - 1)) ∧
    (∀ c₁ c₂ L₁ L₂ : ℕ, CLe B₁ c₁ → CLe B₂ c₂ → LLe B₁ L₁ → LLe B₂ L₂ →
      LLe (series B₁ B₂) (max (max L₁ L₂) (max (c₁ + L₂ - 1) (c₂ + L₁ - 1)))) ∧
    (∀ ρ₁ ρ₂ L₁ L₂ : ℕ, RhoLe B₁ ρ₁ → RhoLe B₂ ρ₂ → LLe B₁ L₁ → LLe B₂ L₂ →
      RhoLe (series B₁ B₂) (max (max ρ₁ ρ₂) (L₁ + L₂ - 1))) :=
  ⟨DK.series_isBlock h₁ h₂, fun _ _ ha hb => DK.ser_cp h₁ h₂ ha hb,
    fun _ _ _ _ hc₁ hc₂ hL₁ hL₂ => DK.ser_L h₁ h₂ hc₁ hc₂ hL₁ hL₂,
    fun _ _ _ _ hr₁ hr₂ hL₁ hL₂ => DK.ser_rho h₁ h₂ hr₁ hr₂ hL₁ hL₂⟩
