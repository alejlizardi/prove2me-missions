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

section Block
variable (Adj : V → V → Prop) (inA : V → Bool) (κ₁ κ₂ : V)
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

section Recol
variable {j j' : ℕ} {A : Fin j → V → V → Prop} {A' : Fin j' → V → V → Prop}
  (S : Fin j → Bool) (f : Fin j → Fin j') (α β : Fin j') (z₀ : V)
/-- The colour `pd` given to the step before, compatible with the old colour `p`. -/
def RCompat (p : Option (Fin j)) (pd : Option (Fin j')) : Prop :=
  (p = none ∧ pd = none) ∨ (∃ c, p = some c ∧ S c = false ∧ pd = some (f c)) ∨
  (∃ c, p = some c ∧ S c = true ∧ (pd = some α ∨ pd = some β))

variable {S f α β z₀}
/-- **Recolouring.** Steps with a colour outside `S` keep their colour (through the injective
`f`); on every maximal run of steps with colours in `S` the new colours alternate `α`, `β`,
starting with `α`. `β` is not available on edges at `z₀`, which may only be the first vertex. -/
theorem recol (hαβ : α ≠ β) (hfα : ∀ c, S c = false → f c ≠ α ∧ f c ≠ β)
    (hinj : ∀ c c', S c = false → S c' = false → f c = f c' → c = c')
    (hN : ∀ c x y, S c = false → A c x y → A' (f c) x y)
    (hα : ∀ c x y, S c = true → A c x y → A' α x y)
    (hβ : ∀ c x y, S c = true → A c x y → x ≠ z₀ → y ≠ z₀ → A' β x y) :
    ∀ (l : List V) (p : Option (Fin j)) (pd : Option (Fin j')), l.Nodup → GAlt A p l →
      RCompat S f α β p pd → (z₀ ∈ l → pd = none ∧ l.head? = some z₀) → GAlt A' pd l
  | [], _, _, _, _, _, _ => trivial
  | [_], _, _, _, _, _, _ => trivial
  | x :: y :: l, p, pd, hnd, ⟨c, hp, hc, h⟩, hcomp, hz => by
    have hzn : z₀ ∉ y :: l := by
      intro hm
      obtain ⟨-, hh⟩ := hz (List.mem_cons_of_mem _ hm)
      cases hh
      exact (List.nodup_cons.1 hnd).1 hm
    have hnext : ∀ d : Fin j', z₀ ∈ y :: l → some d = none ∧ (y :: l).head? = some z₀ :=
      fun _ hm => absurd hm hzn
    by_cases hS : S c = true
    · by_cases hpa : pd = some α
      · have hpn : z₀ ∉ x :: y :: l := fun hm => by rw [(hz hm).1] at hpa; cases hpa
        have hx : x ≠ z₀ := fun e => hpn (by simp [e])
        have hy : y ≠ z₀ := fun e => hpn (by simp [e])
        refine ⟨β, by rw [hpa]; exact fun e => hαβ (Option.some_inj.1 e), hβ c x y hS hc hx hy,
          recol hαβ hfα hinj hN hα hβ (y :: l) (some c) (some β) hnd.of_cons h
            (Or.inr (Or.inr ⟨c, rfl, hS, Or.inr rfl⟩)) (hnext β)⟩
      · exact ⟨α, hpa, hα c x y hS hc,
          recol hαβ hfα hinj hN hα hβ (y :: l) (some c) (some α) hnd.of_cons h
            (Or.inr (Or.inr ⟨c, rfl, hS, Or.inl rfl⟩)) (hnext α)⟩
    · have hS' : S c = false := by simpa using hS
      refine ⟨f c, ?_, hN c x y hS' hc,
        recol hαβ hfα hinj hN hα hβ (y :: l) (some c) (some (f c)) hnd.of_cons h
          (Or.inr (Or.inl ⟨c, rfl, hS', rfl⟩)) (hnext (f c))⟩
      rcases hcomp with ⟨-, rfl⟩ | ⟨c', rfl, hc', rfl⟩ | ⟨c', rfl, -, rfl | rfl⟩
      · simp
      · intro e
        have := hinj c' c hc' hS' (Option.some_inj.1 e)
        exact hp (by rw [this])
      · intro e; exact (hfα c hS').1 (Option.some_inj.1 e).symm
      · intro e; exact (hfα c hS').2 (Option.some_inj.1 e).symm

end Recol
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

theorem head_pair' {a y : α} {l : List α} (hnd : l.Nodup) (hh : l.head? = some a)
    (h : [y, a] <:+: l) : False := by
  cases l with
  | nil => cases hh
  | cons x l =>
    simp only [List.head?_cons, Option.some_inj] at hh; subst hh
    rcases pair_infix_cons h with ⟨-, hy⟩ | h
    · exact (List.nodup_cons.1 hnd).1 (List.mem_of_mem_head? hy)
    · exact (List.nodup_cons.1 hnd).1 (pair_mem h).2

theorem pair_in_mid {x y a b : α} {M : List α} (hM : M ≠ []) (h : [x, y] <:+: a :: (M ++ [b])) :
    x ∈ M ∨ y ∈ M := by
  rcases pair_infix_cons h with ⟨-, hy⟩ | h
  · right
    obtain ⟨z, M', rfl⟩ := List.exists_cons_of_ne_nil hM
    simp at hy; simp [hy]
  · rcases pair_infix_append h with h | h | ⟨h1, -⟩
    · exact Or.inl (pair_mem h).1
    · simpa using h.length_le
    · exact Or.inl (List.mem_of_getLast? h1)

end Pairs
end Gen
end RhoMinK

-- from RhoMinK.Rows.Q_RM_K_8.Blocks
namespace RhoMinK
namespace DK
variable {k : ℕ}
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

section Split
variable {D : Blk k} (hD : IsDoor D) {c : Fin k} {pre post : List ℕ}
  (hpp : D.path c = pre ++ 1 :: 2 :: post) (hh : pre.head? = some 0)
  (hl : post.getLast? = some (D.size - 1)) (h1 : ∀ w ∈ pre, w ≠ 1 ∧ w ≠ 2)
  (h2 : ∀ w ∈ post, w ≠ 1 ∧ w ≠ 2) {d : ℕ} {X : List ℕ} (hX : X.Nodup)
  (hXm : ∀ x, x ∈ X ↔ 1 ≤ x ∧ x ≤ d + 2)
include hD hpp hh hl h1 h2 hX hXm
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
end DK
end RhoMinK

-- from RhoMinK.Rows.Q_RM_K_8.Phi
namespace RhoMinK
namespace DK
variable {k : ℕ}
/-- The inner copy: D's vertex `0` (u′) becomes `m`, the others keep their names. -/
def iota (m x : ℕ) : ℕ := if x = 0 then m else x

theorem phi_path0 (D : Blk k) : (phi D).path 0 = List.range (2 * D.size - 1) := rfl

theorem phi_path_succ {D : Blk k} (hm : 1 ≤ D.size) {c : Fin k} {pre post : List ℕ}
    (hpp : D.path c = pre ++ 1 :: 2 :: post) (h1 : ∀ w ∈ pre, w ≠ 1 ∧ w ≠ 2)
    (h2 : ∀ w ∈ post, w ≠ 1 ∧ w ≠ 2) :
    (phi D).path c.succ = pre.map (ren (D.size - 1)) ++
      ((D.path c).map (iota D.size) ++ [D.size + 1]) ++ post.map (ren (D.size - 1)) := by
  simp only [phi, Fin.cases_succ]
  rw [hpp]
  refine flatMap_split _ _ _ ?_ rfl (fun w h1 h2 => ?_) pre post h1 h2
  · simp only [if_pos rfl]; rw [← hpp]; rfl
  · simp only [h1, h2, if_false, ren]
    split_ifs <;> simp; omega

theorem phi_X {D : Blk k} (hD : IsDoor D) (c : Fin k) :
    ((D.path c).map (iota D.size) ++ [D.size + 1]).Nodup ∧
    ∀ x, x ∈ (D.path c).map (iota D.size) ++ [D.size + 1] ↔ 1 ≤ x ∧ x ≤ D.size - 1 + 2 := by
  have hB := hD.2.2.1
  have h4 := hD.2.1
  refine ⟨?_, fun x => ?_⟩
  · rw [List.nodup_append]
    refine ⟨(nodup_path hB c).map_on (fun a ha b hb e => ?_), List.nodup_singleton _, ?_⟩
    · have := (mem_path hB c).1 ha; have := (mem_path hB c).1 hb
      unfold iota at e; split_ifs at e <;> omega
    · intro a ha b hb e; subst e
      simp at hb; subst hb
      obtain ⟨y, hy, e⟩ := List.mem_map.1 ha
      have := (mem_path hB c).1 hy
      unfold iota at e; split_ifs at e <;> omega
  · simp only [List.mem_append, List.mem_map, List.mem_singleton, mem_path hB]
    constructor
    · rintro (⟨y, hy, rfl⟩ | rfl)
      · unfold iota; split_ifs <;> omega
      · omega
    · intro hx
      by_cases hxm : x = D.size + 1
      · exact Or.inr hxm
      · left
        by_cases hxm' : x = D.size
        · exact ⟨0, by omega, by simp [iota, hxm']⟩
        · exact ⟨x, by omega, by simp [iota]; omega⟩

theorem pair_range {n x y : ℕ} (h : [x, y] <:+: List.range n) : y = x + 1 ∧ y < n := by
  have hc := (List.isChain_range (fun a b => b = a + 1) n).2 (fun _ _ => rfl)
  have := hc.infix h
  simp at this
  exact ⟨this, List.mem_range.1 (pair_mem h).2⟩

theorem ladj_range {n x y : ℕ} (h : ladj (List.range n) x y) :
    (y = x + 1 ∨ x = y + 1) ∧ x < n ∧ y < n := by
  rcases h with h | h
  · have := pair_range h; exact ⟨Or.inl this.1, by omega, this.2⟩
  · have := pair_range h; exact ⟨Or.inr this.1, this.2, by omega⟩

theorem infix_idx {l : List ℕ} {i : ℕ} (h : i + 1 < l.length) :
    [l[i], l[i + 1]] <:+: l := by
  refine ⟨l.take i, l.drop (i + 2), ?_⟩
  conv_rhs => rw [← List.take_append_drop i l, List.drop_eq_getElem_cons (by omega),
    List.drop_eq_getElem_cons (by omega)]
  simp

theorem range_pair {n a : ℕ} (h : a + 1 < n) : [a, a + 1] <:+: List.range n := by
  have := infix_idx (l := List.range n) (i := a) (by simpa using h)
  simpa using this

/-- The edges of colour `c + 1` of Φ(D), classified. -/
theorem phi_edge {D : Blk k} (hD : IsDoor D) {c : Fin k} {x y : ℕ}
    (h : ladj ((phi D).path c.succ) x y) :
    (∃ a b, ladj (D.path c) a b ∧ a < D.size ∧ b < D.size ∧ x = iota D.size a ∧ y = iota D.size b) ∨
    ((x = D.size - 1 ∧ y = D.size + 1) ∨ (x = D.size + 1 ∧ y = D.size - 1)) ∨
    (∃ a b, ladj (D.path c) a b ∧ a ≠ 1 ∧ a ≠ 2 ∧ b ≠ 1 ∧ b ≠ 2 ∧ a < D.size ∧ b < D.size ∧
      x = ren (D.size - 1) a ∧ y = ren (D.size - 1) b) ∨
    (∃ a, ladj (D.path c) a 1 ∧ a ≠ 1 ∧ a ≠ 2 ∧ a < D.size ∧
      ((x = ren (D.size - 1) a ∧ y = D.size) ∨ (x = D.size ∧ y = ren (D.size - 1) a))) ∨
    (∃ a, ladj (D.path c) 2 a ∧ a ≠ 0 ∧ a ≠ 1 ∧ a ≠ 2 ∧ a < D.size ∧
      ((x = D.size + 1 ∧ y = ren (D.size - 1) a) ∨ (x = ren (D.size - 1) a ∧ y = D.size + 1))) := by
  have hB := hD.2.2.1
  have h4 := hD.2.1
  obtain ⟨pre, post, hpp, hh, hl, h1, h2⟩ := door_split hD c
  have hlt : ∀ a, a ∈ D.path c → a < D.size := fun a ha => (mem_path hB c).1 ha
  have hhead : (D.path c).head? = some 0 := (hB.2 c).2.1
  have hlast : (D.path c).getLast? = some (D.size - 1) := (hB.2 c).2.2
  have one : ∀ {x y : ℕ}, [x, y] <:+: (phi D).path c.succ →
      (∃ a b, [a, b] <:+: D.path c ∧ x = iota D.size a ∧ y = iota D.size b) ∨
      (x = D.size - 1 ∧ y = D.size + 1) ∨
      (∃ a b, [a, b] <:+: D.path c ∧ a ≠ 1 ∧ a ≠ 2 ∧ b ≠ 1 ∧ b ≠ 2 ∧
        x = ren (D.size - 1) a ∧ y = ren (D.size - 1) b) ∨
      (∃ a, [a, 1] <:+: D.path c ∧ a ≠ 1 ∧ a ≠ 2 ∧ x = ren (D.size - 1) a ∧ y = D.size) ∨
      (∃ a, [2, a] <:+: D.path c ∧ a ≠ 1 ∧ a ≠ 2 ∧ x = D.size + 1 ∧ y = ren (D.size - 1) a) := by
    intro x y hxy
    rw [phi_path_succ (by omega) hpp h1 h2] at hxy
    rcases split_pair hpp hh hl h1 h2 (phi_X hD c).2 hxy with h | h | ⟨a, h3, h4, h5, h6, hy⟩ |
        ⟨a, h3, h4, h5, hx, h6⟩
    · rcases pair_infix_append h with h | h | ⟨hx, hy⟩
      · obtain ⟨a, b, hab, rfl, rfl⟩ := pair_infix_map _ h
        exact Or.inl ⟨a, b, hab, rfl, rfl⟩
      · simpa using h.length_le
      · rw [List.getLast?_map, hlast] at hx
        simp at hx hy
        exact Or.inr (Or.inl ⟨by rw [← hx]; simp [iota]; omega, hy.symm⟩)
    · exact Or.inr (Or.inr (Or.inl h))
    · rw [List.head?_append, List.head?_map, hhead] at hy
      simp [iota] at hy
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a, h3, h4, h5, h6, hy.symm⟩)))
    · simp at hx
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨a, h3, h4, h5, hx.symm, h6⟩)))
  have hnd := nodup_path hB c
  have fix : ∀ {x y : ℕ}, [x, y] <:+: (phi D).path c.succ → ∀ swap : Bool,
      (∃ a b, ladj (D.path c) a b ∧ a < D.size ∧ b < D.size ∧
        (if swap then y else x) = iota D.size a ∧ (if swap then x else y) = iota D.size b) ∨
      (((if swap then y else x) = D.size - 1 ∧ (if swap then x else y) = D.size + 1) ∨
        ((if swap then y else x) = D.size + 1 ∧ (if swap then x else y) = D.size - 1)) ∨
      (∃ a b, ladj (D.path c) a b ∧ a ≠ 1 ∧ a ≠ 2 ∧ b ≠ 1 ∧ b ≠ 2 ∧ a < D.size ∧ b < D.size ∧
        (if swap then y else x) = ren (D.size - 1) a ∧ (if swap then x else y) = ren (D.size - 1) b) ∨
      (∃ a, ladj (D.path c) a 1 ∧ a ≠ 1 ∧ a ≠ 2 ∧ a < D.size ∧
        (((if swap then y else x) = ren (D.size - 1) a ∧ (if swap then x else y) = D.size) ∨
          ((if swap then y else x) = D.size ∧ (if swap then x else y) = ren (D.size - 1) a))) ∨
      (∃ a, ladj (D.path c) 2 a ∧ a ≠ 0 ∧ a ≠ 1 ∧ a ≠ 2 ∧ a < D.size ∧
        (((if swap then y else x) = D.size + 1 ∧ (if swap then x else y) = ren (D.size - 1) a) ∨
          ((if swap then y else x) = ren (D.size - 1) a ∧ (if swap then x else y) = D.size + 1))) := by
    intro x y hxy swap
    rcases one hxy with ⟨a, b, hab, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨a, b, hab, a1, a2, b1, b2, rfl, rfl⟩ |
        ⟨a, hab, a1, a2, rfl, rfl⟩ | ⟨a, hab, a1, a2, rfl, rfl⟩
    · have := hlt a (pair_mem hab).1; have := hlt b (pair_mem hab).2
      cases swap
      · exact Or.inl ⟨a, b, Or.inl hab, by assumption, by assumption, rfl, rfl⟩
      · exact Or.inl ⟨b, a, Or.inr hab, by assumption, by assumption, rfl, rfl⟩
    · cases swap
      · exact Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩))
      · exact Or.inr (Or.inl (Or.inr ⟨rfl, rfl⟩))
    · have := hlt a (pair_mem hab).1; have := hlt b (pair_mem hab).2
      cases swap
      · exact Or.inr (Or.inr (Or.inl ⟨a, b, Or.inl hab, a1, a2, b1, b2, by assumption,
          by assumption, rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨b, a, Or.inr hab, b1, b2, a1, a2, by assumption,
          by assumption, rfl, rfl⟩))
    · have := hlt a (pair_mem hab).1
      cases swap
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a, Or.inl hab, a1, a2, this, Or.inl ⟨rfl, rfl⟩⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a, Or.inl hab, a1, a2, this, Or.inr ⟨rfl, rfl⟩⟩)))
    · have := hlt a (pair_mem hab).2
      have a0 : a ≠ 0 := by
        rintro rfl; exact head_pair' hnd hhead hab
      cases swap
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨a, Or.inl hab, a0, a1, a2, this, Or.inl ⟨rfl, rfl⟩⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨a, Or.inl hab, a0, a1, a2, this, Or.inr ⟨rfl, rfl⟩⟩)))
  rcases h with h | h
  · simpa using fix h false
  · simpa using fix h true

theorem plusAdj_lt {j : ℕ} {D : Blk j} {d : Fin (j + 1)} (h : d.val < j) {a b : ℕ} :
    plusAdj D d a b ↔ ladj (D.path ⟨d.val, h⟩) a b := by
  unfold plusAdj; rw [dif_pos h]

theorem plusAdj_last {j : ℕ} {D : Blk j} {d : Fin (j + 1)} (h : d.val = j) {a b : ℕ} :
    plusAdj D d a b ↔ (∃ c0 : Fin j, c0.val = 0 ∧ ladj (D.path c0) a b) ∧
      ¬ ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) := by
  unfold plusAdj; rw [dif_neg (by omega)]

theorem plus_phi {D : Blk k} {c : Fin (k + 2)} {x y : ℕ} (h : plusAdj (phi D) c x y) :
    (c.val = 0 ∧ (y = x + 1 ∨ x = y + 1) ∧ x < 2 * D.size - 1 ∧ y < 2 * D.size - 1) ∨
    (c.val = k + 1 ∧ ((y = x + 1 ∨ x = y + 1) ∧ x < 2 * D.size - 1 ∧ y < 2 * D.size - 1) ∧
      ¬ ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0))) ∨
    (∃ c' : Fin k, c.val = c'.val + 1 ∧ ladj ((phi D).path c'.succ) x y) := by
  unfold plusAdj at h
  split_ifs at h with hc
  · rcases Nat.eq_zero_or_pos c.val with h0 | h0
    · left
      have e : (⟨c.val, hc⟩ : Fin (k + 1)) = 0 := Fin.ext h0
      rw [e, phi_path0] at h
      exact ⟨h0, ladj_range h⟩
    · right; right
      refine ⟨⟨c.val - 1, by omega⟩, by simp; omega, ?_⟩
      have e : (⟨c.val, hc⟩ : Fin (k + 1)) = (⟨c.val - 1, by omega⟩ : Fin k).succ :=
        Fin.ext (by simp; omega)
      rwa [e] at h
  · right; left
    obtain ⟨⟨c0, hc0, h1⟩, h2⟩ := h
    have e : c0 = 0 := Fin.ext hc0
    rw [e, phi_path0] at h1
    exact ⟨by omega, ladj_range h1, h2⟩

/-- All edges of G⁺(Φ(D)), with the names of their ends worked out. -/
theorem phiM {D : Blk k} (hD : IsDoor D) {c : Fin (k + 2)} {x y : ℕ}
    (h : plusAdj (phi D) c x y) :
    (c.val = 0 ∧ (y = x + 1 ∨ x = y + 1) ∧ x < 2 * D.size - 1 ∧ y < 2 * D.size - 1) ∨
    (c.val = k + 1 ∧ ((y = x + 1 ∨ x = y + 1) ∧ x < 2 * D.size - 1 ∧ y < 2 * D.size - 1) ∧
      ¬ ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0))) ∨
    (∃ c' : Fin k, c.val = c'.val + 1 ∧
      ((∃ a b, ladj (D.path c') a b ∧ a < D.size ∧ b < D.size ∧
          ((a = 0 ∧ x = D.size) ∨ (a ≠ 0 ∧ x = a)) ∧ ((b = 0 ∧ y = D.size) ∨ (b ≠ 0 ∧ y = b))) ∨
        ((x = D.size - 1 ∧ y = D.size + 1) ∨ (x = D.size + 1 ∧ y = D.size - 1)) ∨
        (∃ a b, ladj (D.path c') a b ∧ a < D.size ∧ b < D.size ∧
          ((a = 0 ∧ x = 0) ∨ (3 ≤ a ∧ x = a + (D.size - 1))) ∧
          ((b = 0 ∧ y = 0) ∨ (3 ≤ b ∧ y = b + (D.size - 1)))) ∨
        (∃ a, ladj (D.path c') a 1 ∧ a < D.size ∧
          ((a = 0 ∧ ((x = 0 ∧ y = D.size) ∨ (x = D.size ∧ y = 0))) ∨
            (3 ≤ a ∧ ((x = a + (D.size - 1) ∧ y = D.size) ∨ (x = D.size ∧ y = a + (D.size - 1)))))) ∨
        (∃ a, ladj (D.path c') 2 a ∧ 3 ≤ a ∧ a < D.size ∧
          ((x = D.size + 1 ∧ y = a + (D.size - 1)) ∨ (x = a + (D.size - 1) ∧ y = D.size + 1))))) := by
  rcases plus_phi h with h | h | ⟨c', hc, he⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · refine Or.inr (Or.inr ⟨c', hc, ?_⟩)
    rcases phi_edge hD he with ⟨a, b, hab, ha, hb, rfl, rfl⟩ | hv |
        ⟨a, b, hab, a1, a2, b1, b2, ha, hb, rfl, rfl⟩ | ⟨a, hab, a1, a2, ha, hxy⟩ |
        ⟨a, hab, a0, a1, a2, ha, hxy⟩
    · left; refine ⟨a, b, hab, ha, hb, ?_, ?_⟩ <;> (unfold iota; split_ifs <;> omega)
    · right; left; exact hv
    · right; right; left; refine ⟨a, b, hab, ha, hb, ?_, ?_⟩ <;> (unfold ren; split_ifs <;> omega)
    · right; right; right; left; refine ⟨a, hab, ha, ?_⟩; unfold ren at hxy; split_ifs at hxy <;> omega
    · right; right; right; right
      refine ⟨a, hab, by omega, ha, ?_⟩; unfold ren at hxy; split_ifs at hxy <;> omega

/-- κ̃: the inner copy back to D (u′ = m ↦ 0, the other inner vertices keep their names). -/
def kap (m x : ℕ) : ℕ := if x = m then 0 else x

section G3
variable {D : Blk k} (hD : IsDoor D)
include hD
theorem phi_inside {c : Fin (k + 2)} {x y : ℕ} (h : plusAdj (phi D) c x y)
    (hx : 1 ≤ x ∧ x ≤ D.size) (hy : 1 ≤ y ∧ y ≤ D.size)
    (hβ : ¬ ((x = D.size - 1 ∧ y = D.size) ∨ (x = D.size ∧ y = D.size - 1))) :
    ((c.val = 0 ∨ c.val = k + 1) ∧ x ≠ D.size ∧ y ≠ D.size ∧ ladj (List.range D.size) x y) ∨
    (∃ c' : Fin k, c.val = c'.val + 1 ∧ ladj (D.path c') (kap D.size x) (kap D.size y)) := by
  have h4 := hD.2.1
  rcases phiM hD h with ⟨hc, hR⟩ | ⟨hc, hR, -⟩ | ⟨c', hc, ⟨a, b, hab, ha, hb, hxa, hyb⟩ | hv |
      ⟨a, b, -, ha, hb, hxa, hyb⟩ | ⟨a, -, ha, hxy⟩ | ⟨a, -, ha3, ha, hxy⟩⟩
  · left; refine ⟨Or.inl hc, by omega, by omega, ?_⟩
    rcases hR.1 with e | e
    · subst e; exact Or.inl (range_pair (by omega))
    · subst e; exact Or.inr (range_pair (by omega))
  · left; refine ⟨Or.inr hc, by omega, by omega, ?_⟩
    rcases hR.1 with e | e
    · subst e; exact Or.inl (range_pair (by omega))
    · subst e; exact Or.inr (range_pair (by omega))
  · right; refine ⟨c', hc, ?_⟩
    have e1 : kap D.size x = a := by unfold kap; split_ifs <;> omega
    have e2 : kap D.size y = b := by unfold kap; split_ifs <;> omega
    rw [e1, e2]; exact hab
  · omega
  · omega
  · omega
  · omega

end G3
/-- The colours recoloured in chains: Φ's colours 0, 1 and the extra colour `k + 1`. -/
def Scol (k : ℕ) (c : Fin (k + 2)) : Bool := decide (c.val = 0 ∨ c.val = 1 ∨ c.val = k + 1)

/-- The other colours `c + 1` of Φ go back to D's colour `c`. -/
def fcol (k : ℕ) (c : Fin (k + 2)) : Fin (k + 1) := ⟨c.val - 1, by omega⟩

theorem scol_false {c : Fin (k + 2)} :
    Scol k c = false ↔ ¬ (c.val = 0 ∨ c.val = 1 ∨ c.val = k + 1) := by
  simp only [Scol, decide_eq_false_iff_not]

theorem scol_true {c : Fin (k + 2)} :
    Scol k c = true ↔ (c.val = 0 ∨ c.val = 1 ∨ c.val = k + 1) := by
  simp only [Scol, decide_eq_true_eq]

theorem scol_ab (hk : 1 ≤ k) : (⟨0, by omega⟩ : Fin (k + 1)) ≠ Fin.last k := by
  intro e; have : 0 = k := congrArg Fin.val e; omega

theorem scol_f (c : Fin (k + 2)) (h : Scol k c = false) :
    fcol k c ≠ ⟨0, by omega⟩ ∧ fcol k c ≠ Fin.last k := by
  rw [scol_false] at h
  refine ⟨fun e => ?_, fun e => ?_⟩
  · have : c.val - 1 = 0 := congrArg Fin.val e
    omega
  · have : c.val - 1 = k := congrArg Fin.val e
    omega

theorem scol_inj (c c' : Fin (k + 2)) (h : Scol k c = false) (h' : Scol k c' = false)
    (e : fcol k c = fcol k c') : c = c' := by
  rw [scol_false] at h h'
  have : c.val - 1 = c'.val - 1 := congrArg Fin.val e
  exact Fin.ext (by omega)

section G3b
variable {D : Blk k} (hD : IsDoor D)
include hD
theorem dpath0 : D.path ⟨0, by have := hD.1; omega⟩ = List.range D.size := hD.2.2.2.1 _ rfl

/-- **Step 2 of R2.9**: a PC u′–v′ path of G⁺(Φ(D)) inside the inner copy through the slot begins
u′, x₀′ (by (G3) of D′, after recolouring the H₁-chains). -/
theorem step2 {M : List ℕ} (hMi : ∀ y ∈ M, 1 ≤ y ∧ y + 2 ≤ D.size)
    (hnd : (D.size :: (M ++ [D.size - 1])).Nodup)
    (hP : GAlt (plusAdj (phi D)) none (D.size :: (M ++ [D.size - 1])))
    (hu : UsesEdge (D.size :: (M ++ [D.size - 1])) 1 2) : ∃ r, M = 1 :: r := by
  have h4 := hD.2.1
  have hk := hD.1
  have hQin : ∀ y ∈ D.size :: (M ++ [D.size - 1]), 1 ≤ y ∧ y ≤ D.size := by
    intro y hy
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | hy | rfl
    · omega
    · have := hMi y hy; omega
    · omega
  have hM0 : M ≠ [] := by
    rintro rfl
    rcases hu with h | h <;> (have := (pair_mem h).1; simp at this; omega)
  have hA : GAlt (fun c x y => plusAdj (phi D) c x y ∧ (1 ≤ x ∧ x ≤ D.size) ∧
      (1 ≤ y ∧ y ≤ D.size) ∧ ¬ ((x = D.size - 1 ∧ y = D.size) ∨ (x = D.size ∧ y = D.size - 1)))
      none (D.size :: (M ++ [D.size - 1])) := by
    refine galt_mono_on hP (fun c x y hxy h =>
      ⟨h, hQin x (pair_mem hxy).1, hQin y (pair_mem hxy).2, ?_⟩)
    rcases pair_in_mid hM0 hxy with hx | hy
    · have := hMi x hx; omega
    · have := hMi y hy; omega
  have hR := recol (S := Scol k) (f := fcol k) (α := ⟨0, by omega⟩) (β := Fin.last k)
    (z₀ := D.size) (A' := fun d x y => plusAdj D d (kap D.size x) (kap D.size y))
    (scol_ab (by omega)) (scol_f) (scol_inj)
    (by
      rintro c x y hS ⟨h, hx, hy, hβ⟩
      rw [scol_false] at hS
      rcases phi_inside hD h hx hy hβ with ⟨hc, -⟩ | ⟨c', hc, h'⟩
      · omega
      · show plusAdj D (fcol k c) _ _
        rw [plusAdj_lt (by simp [fcol]; omega)]
        have e : (⟨(fcol k c).val, by simp [fcol]; omega⟩ : Fin k) = c' := Fin.ext (by simp [fcol]; omega)
        rw [e]; exact h')
    (by
      rintro c x y hS ⟨h, hx, hy, hβ⟩
      rw [scol_true] at hS
      show plusAdj D ⟨0, _⟩ _ _
      rw [plusAdj_lt (by simp; omega)]
      simp only
      rw [dpath0 hD]
      rcases phi_inside hD h hx hy hβ with ⟨-, hxm, hym, h'⟩ | ⟨c', hc, h'⟩
      · have e1 : kap D.size x = x := by unfold kap; split_ifs <;> omega
        have e2 : kap D.size y = y := by unfold kap; split_ifs <;> omega
        rw [e1, e2]; exact h'
      · rw [hD.2.2.2.1 c' (by omega)] at h'; exact h')
    (by
      rintro c x y hS ⟨h, hx, hy, hβ⟩ hxm hym
      rw [scol_true] at hS
      show plusAdj D (Fin.last k) _ _
      rw [plusAdj_last (by simp)]
      have e1 : kap D.size x = x := by unfold kap; split_ifs <;> omega
      have e2 : kap D.size y = y := by unfold kap; split_ifs <;> omega
      rw [e1, e2]
      refine ⟨⟨⟨0, by omega⟩, rfl, ?_⟩, by omega⟩
      rw [dpath0 hD]
      rcases phi_inside hD h hx hy hβ with ⟨-, -, -, h'⟩ | ⟨c', hc, h'⟩
      · exact h'
      · rw [hD.2.2.2.1 c' (by omega), e1, e2] at h'; exact h')
    _ none none hnd hA (Or.inl ⟨rfl, rfl⟩) (fun _ => ⟨rfl, rfl⟩)
  have hmap := galt_map (kap D.size) (fun c x y h => h) none _ hR
  have hnd' : ((D.size :: (M ++ [D.size - 1])).map (kap D.size)).Nodup :=
    hnd.map_on (fun a ha b hb e => by
      have := hQin a ha; have := hQin b hb; unfold kap at e; split_ifs at e <;> omega)
  obtain ⟨y, r, rfl⟩ := List.exists_cons_of_ne_nil hM0
  have hy := hMi y (by simp)
  have hpre := hD.2.2.2.2.2.2 _ ⟨hnd', (nalt_iff _ _ _).2 hmap⟩ (by simp [kap])
    (by simp [kap]; omega)
    (by
      have e1 : kap D.size 1 = 1 := by unfold kap; split_ifs <;> omega
      have e2 : kap D.size 2 = 2 := by unfold kap; split_ifs <;> omega
      rcases hu with h | h
      · left; have := h.map (kap D.size); rwa [List.map_cons, List.map_cons, e1, e2] at this
      · right; have := h.map (kap D.size); rwa [List.map_cons, List.map_cons, e1, e2] at this)
  obtain ⟨t, ht⟩ := hpre
  simp only [List.map_cons, List.cons_append, List.nil_append, List.cons.injEq] at ht
  have : kap D.size y = 1 := ht.2.1.symm
  by_cases hym : y = D.size
  · omega
  · unfold kap at this; rw [if_neg hym] at this; subst this; exact ⟨r, rfl⟩

end G3b
end DK
end RhoMinK

open RhoMinK in
theorem solution (k : ℕ) (D : Blk k) (hD : IsDoor D) (M : List ℕ)
    (hM : ∀ y ∈ M, 1 ≤ y ∧ y + 2 ≤ D.size)
    (hP : NPC (plusAdj (phi D)) (D.size :: (M ++ [D.size - 1])))
    (hu : UsesEdge (D.size :: (M ++ [D.size - 1])) 1 2) : ∃ r, M = 1 :: r :=
  DK.step2 hD hM ((npc_iff _ _).1 hP).1 ((npc_iff _ _).1 hP).2 hu
