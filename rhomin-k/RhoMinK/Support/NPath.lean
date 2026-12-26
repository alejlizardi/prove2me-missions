/-
# PC paths on lists: reversal, restriction, colour maps, recolouring of chains, crossings

Generic lemmas for `GAlt`/`GPC` (Support/GPath) and `NAlt`/`NPC` (Defs/Door), used by the door
gadget row (Q-RM-K.8) and reusable by any substitution argument on lists.

* `nalt_iff`, `npc_iff`: `NAlt = GAlt` on `ℕ`.
* `galt_mono_on`: a path stays PC for an adjacency that contains its own steps.
* `galt_cmap`: an injective map of colours.
* `galt_reverse`, `gpc_reverse`: PC paths of a symmetric adjacency reverse.
* `galt_mid`: the two steps at an inner vertex have different colours.
* `recol`: recolouring of chains (the steps whose colour lies in a set `S` get alternately two
  colours `α`, `β`; `β` is not needed on the first step at a vertex `z₀`).
* `cross`: a path with both ends outside a block attached at two corners that meets the block's
  interior crosses it once: `P = s ++ κ :: M ++ κ' :: t`.
* pair-infix facts on lists.
-/
import RhoMinK.Support.GPath
import RhoMinK.Defs.Door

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

theorem galt_cmap {j j' : ℕ} {A : Fin j → V → V → Prop} {B : Fin j' → V → V → Prop}
    (e : Fin j → Fin j') (he : Function.Injective e) (h : ∀ c x y, A c x y → B (e c) x y) :
    ∀ (p : Option (Fin j)) (l : List V), GAlt A p l → GAlt B (p.map e) l
  | _, [], _ => trivial
  | _, [_], _ => trivial
  | p, x :: y :: l, ⟨c, hp, hc, hr⟩ =>
    ⟨e c, by cases p <;> simp_all [he.eq_iff], h c x y hc, galt_cmap e he h (some c) (y :: l) hr⟩

theorem galt_mid {A : Fin k → V → V → Prop} {p : Option (Fin k)} {x y z : V} :
    ∀ (s r : List V), GAlt A p (s ++ x :: y :: z :: r) →
      ∃ c₁ c₂, c₁ ≠ c₂ ∧ A c₁ x y ∧ A c₂ y z := by
  intro s r h
  obtain ⟨q, hq⟩ := galt_append_right s _ h
  obtain ⟨c₁, -, h1, c₂, h2, h3, -⟩ := hq
  exact ⟨c₁, c₂, fun e => h2 (by rw [e]), h1, h3⟩

/-! ### Two-sided PC condition and reversal -/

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


/-! ### Recolouring chains -/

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

/-! ### Pairs in lists -/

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

theorem head_pair {a y : α} {l : List α} (hnd : l.Nodup) (hh : l.head? = some a)
    (h : [a, y] <:+: l) : ∃ r, l = a :: y :: r := by
  cases l with
  | nil => cases hh
  | cons x l =>
    simp only [List.head?_cons, Option.some_inj] at hh; subst hh
    rcases pair_infix_cons h with ⟨-, hy⟩ | h
    · cases l with
      | nil => cases hy
      | cons z l => simp at hy; subst hy; exact ⟨l, rfl⟩
    · exact absurd (pair_mem h).1 (List.nodup_cons.1 hnd).1

theorem head_pair' {a y : α} {l : List α} (hnd : l.Nodup) (hh : l.head? = some a)
    (h : [y, a] <:+: l) : False := by
  cases l with
  | nil => cases hh
  | cons x l =>
    simp only [List.head?_cons, Option.some_inj] at hh; subst hh
    rcases pair_infix_cons h with ⟨-, hy⟩ | h
    · exact (List.nodup_cons.1 hnd).1 (List.mem_of_mem_head? hy)
    · exact (List.nodup_cons.1 hnd).1 (pair_mem h).2

theorem second_pair {a b c : α} {r : List α} (hnd : (a :: b :: r).Nodup)
    (h : [b, c] <:+: a :: b :: r) : r.head? = some c := by
  rcases pair_infix_cons h with ⟨e, -⟩ | h
  · subst e; simp at hnd
  · exact (head_pair hnd.of_cons rfl h).elim fun r' e => by
      simp only [List.cons.injEq] at e; rw [e.2]; rfl

theorem second_pair' {a b c : α} {r : List α} (hnd : (a :: b :: r).Nodup)
    (h : [c, b] <:+: a :: b :: r) : c = a := by
  rcases pair_infix_cons h with ⟨e, -⟩ | h
  · exact e
  · exact (head_pair' hnd.of_cons rfl h).elim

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

theorem nodup_mid_not_mem {x : α} {s Q t : List α} (hnd : (s ++ Q ++ t).Nodup) (hx : x ∈ Q) :
    x ∉ s ∧ x ∉ t := by
  rw [List.nodup_append, List.nodup_append] at hnd
  refine ⟨fun hs => ?_, fun ht => ?_⟩
  · exact hnd.1.2.2 x hs x hx rfl
  · exact hnd.2.2 x (List.mem_append_right _ hx) x ht rfl

end Pairs

/-! ### Crossing a block attached at two corners -/

section Cross

variable (Adj : V → V → Prop) (inA : V → Bool) (κ₁ κ₂ : V)
variable {Adj inA κ₁ κ₂}

theorem cross (hout : ∀ x y, Adj x y → inA x = true → inA y = false → x = κ₁ ∨ x = κ₂)
    (hin : ∀ x y, Adj x y → inA x = false → inA y = true → y = κ₁ ∨ y = κ₂)
    {P : List V} (hnd : P.Nodup) (hch : P.IsChain Adj)
    (hh : ∀ x ∈ P.head?, inA x = false) (hl : ∀ x ∈ P.getLast?, inA x = false)
    {x : V} (hx : x ∈ P) (hxA : inA x = true) (hx1 : x ≠ κ₁) (hx2 : x ≠ κ₂) :
    ∃ s M t κ κ', P = s ++ κ :: (M ++ κ' :: t) ∧ ((κ = κ₁ ∧ κ' = κ₂) ∨ (κ = κ₂ ∧ κ' = κ₁)) ∧
      x ∈ M ∧ (∀ y ∈ M, inA y = true ∧ y ≠ κ₁ ∧ y ≠ κ₂) ∧ (∀ y ∈ s, inA y = false) ∧
      (∀ y ∈ t, inA y = false) := by
  obtain ⟨s₀, t₀, rfl⟩ := List.append_of_mem hx
  have pc := piece Adj inA κ₁ κ₂ hout hin
  -- a corner before x
  have hA : ∃ κ ∈ s₀, κ = κ₁ ∨ κ = κ₂ := by
    by_contra hne
    push Not at hne
    have hc : (s₀ ++ [x]).IsChain Adj := hch.infix ⟨[], t₀, by simp⟩
    rcases pc (s₀ ++ [x]) hc (by
      intro y hy; simp at hy; rcases hy with hy | rfl
      · exact hne y hy
      · exact ⟨hx1, hx2⟩) with ⟨-, hall⟩ | hall
    · cases s₀ with
      | nil => exact absurd (hh x (by simp)) (by simp [hxA])
      | cons y s₀ =>
        have := hh y (by simp); rw [hall y (by simp)] at this; cases this
    · rw [hall x (by simp)] at hxA; cases hxA
  have hB : ∃ κ ∈ t₀, κ = κ₁ ∨ κ = κ₂ := by
    by_contra hne
    push Not at hne
    have hc : (x :: t₀).IsChain Adj := hch.infix ⟨s₀, [], by simp⟩
    rcases pc (x :: t₀) hc (by
      intro y hy; simp at hy; rcases hy with rfl | hy
      · exact ⟨hx1, hx2⟩
      · exact hne y hy) with ⟨-, hall⟩ | hall
    · have hlast : (s₀ ++ x :: t₀).getLast? = (x :: t₀).getLast? := by
        rw [List.getLast?_append_of_ne_nil _ (by simp)]
      obtain ⟨z, hz⟩ : ∃ z, (x :: t₀).getLast? = some z := ⟨_, List.getLast?_eq_some_getLast (by simp)⟩
      have h1 := hl z (by rw [hlast, hz]; rfl)
      rw [hall z (List.mem_of_getLast? hz)] at h1; cases h1
    · rw [hall x (by simp)] at hxA; cases hxA
  obtain ⟨κ, hκ, hκc⟩ := hA
  obtain ⟨κ', hκ', hκc'⟩ := hB
  obtain ⟨s, M₁, rfl⟩ := List.append_of_mem hκ
  obtain ⟨M₂, t, rfl⟩ := List.append_of_mem hκ'
  have eq : (s ++ κ :: M₁) ++ x :: (M₂ ++ κ' :: t) = s ++ κ :: ((M₁ ++ x :: M₂) ++ κ' :: t) := by
    simp
  rw [eq] at hnd hch hh hl ⊢
  have n1 := nodup_mid hnd
  have eq2 : s ++ κ :: ((M₁ ++ x :: M₂) ++ κ' :: t) = (s ++ κ :: (M₁ ++ x :: M₂)) ++ κ' :: t := by
    simp
  have n2 := nodup_mid (eq2 ▸ hnd)
  have hne : κ ≠ κ' := fun e => n1.2 (by simp [e])
  have hor : (κ = κ₁ ∧ κ' = κ₂) ∨ (κ = κ₂ ∧ κ' = κ₁) := by
    rcases hκc with rfl | rfl <;> rcases hκc' with rfl | rfl
    · exact absurd rfl hne
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd rfl hne
  have nc : ∀ y, y ≠ κ → y ≠ κ' → y ≠ κ₁ ∧ y ≠ κ₂ := by
    intro y h1 h2
    rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨h1, h2⟩
    · exact ⟨h2, h1⟩
  have ne : ∀ {a y : V} {l : List V}, a ∉ l → y ∈ l → y ≠ a := fun h hy e => h (e ▸ hy)
  have hM : ∀ y ∈ M₁ ++ x :: M₂, y ≠ κ₁ ∧ y ≠ κ₂ := fun y hy =>
    nc y (ne n1.2 (by simp only [List.mem_append] at hy ⊢; exact Or.inl hy))
      (ne n2.1 (by simp only [List.mem_append, List.mem_cons] at hy ⊢; tauto))
  have cM := pc (M₁ ++ x :: M₂) (hch.infix ⟨s ++ [κ], κ' :: t, by simp⟩) hM
  have hMin : ∀ y ∈ M₁ ++ x :: M₂, inA y = true := by
    rcases cM with ⟨-, h⟩ | h
    · exact h
    · have := h x (by simp); rw [hxA] at this; cases this
  refine ⟨s, M₁ ++ x :: M₂, t, κ, κ', rfl, hor, by simp, fun y hy => ⟨hMin y hy, hM y hy⟩, ?_, ?_⟩
  · have hs : ∀ y ∈ s, y ≠ κ₁ ∧ y ≠ κ₂ := fun y hy =>
      nc y (ne n1.1 hy) (ne n2.1 (by simp [hy]))
    rcases pc s (hch.infix ⟨[], κ :: ((M₁ ++ x :: M₂) ++ κ' :: t), by simp⟩) hs with ⟨hne, hall⟩ | h
    · obtain ⟨y, s', rfl⟩ := List.exists_cons_of_ne_nil hne
      have := hh y (by simp); rw [hall y (by simp)] at this; cases this
    · exact h
  · have ht : ∀ y ∈ t, y ≠ κ₁ ∧ y ≠ κ₂ := fun y hy =>
      nc y (ne n1.2 (by simp [hy])) (ne n2.2 hy)
    rcases pc t (hch.infix ⟨s ++ κ :: (M₁ ++ x :: M₂) ++ [κ'], [], by simp⟩) ht with ⟨hne, hall⟩ | h
    · obtain ⟨z, hz⟩ : ∃ z, t.getLast? = some z := ⟨_, List.getLast?_eq_some_getLast hne⟩
      have h1 := hl z (by
        rw [eq2, List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_cons, hz]; rfl)
      rw [hall z (List.mem_of_getLast? hz)] at h1; cases h1
    · exact h

end Cross

end Gen

end RhoMinK
