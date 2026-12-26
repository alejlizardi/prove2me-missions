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

theorem galt_chain {A : Fin k → V → V → Prop} :
    ∀ (p : Option (Fin k)) (l : List V), GAlt A p l → l.IsChain (fun u v => ∃ c, A c u v)
  | _, [], _ => List.IsChain.nil
  | _, [_], _ => List.IsChain.singleton _
  | _, _ :: _ :: _, ⟨c, _, hc, h⟩ => List.isChain_cons_cons.2 ⟨⟨c, hc⟩, galt_chain _ _ h⟩

/-- The previous colour only matters through the colour of the first step. -/
theorem galt_recolour {A : Fin k → V → V → Prop} :
    ∀ {q : Option (Fin k)} {l : List V}, GAlt A q l →
      ∃ d : Option (Fin k), ∀ c : Fin k, d ≠ some c → GAlt A (some c) l
  | _, [], _ => ⟨none, fun _ _ => trivial⟩
  | _, [_], _ => ⟨none, fun _ _ => trivial⟩
  | _, _ :: _ :: _, ⟨c', _, hc, h⟩ => ⟨some c', fun _ hne => ⟨c', fun e => hne e.symm, hc, h⟩⟩

theorem getLast?_cons_ne {x : V} {t : List V} (ht : t ≠ []) : (x :: t).getLast? = t.getLast? := by
  cases t with
  | nil => exact absurd rfl ht
  | cons y t => rw [List.getLast?_cons_cons]

theorem split_first (emb : V → Option W) :
    ∀ l : List V, l ≠ [] → (∀ z ∈ l.getLast?, emb z ≠ none) →
      ∃ M z R, l = M ++ z :: R ∧ (∀ m ∈ M, emb m = none) ∧ emb z ≠ none
  | [], h, _ => absurd rfl h
  | x :: t, _, hl => by
    by_cases hx : emb x = none
    · have ht : t ≠ [] := by
        rintro rfl; exact hl x (by simp) hx
      obtain ⟨M, z, R, rfl, hM, hz⟩ := split_first emb t ht (by
        intro z hz; apply hl; rw [getLast?_cons_ne ht]; exact hz)
      exact ⟨x :: M, z, R, rfl, by simpa [hx] using hM, hz⟩
    · exact ⟨[], x, t, rfl, by simp, hx⟩

theorem run_blk {β : Type*} {R' : V → V → Prop} (emb : V → Option W) (blk : V → β)
    (hint : ∀ x y, R' x y → emb x = none → blk y = blk x) (z : V) (R : List V) :
    ∀ (M : List V) (y : V), (y :: (M ++ z :: R)).IsChain R' → emb y = none →
      (∀ m ∈ M, emb m = none) → ∀ w, w = y ∨ w ∈ M ∨ w = z → blk w = blk y
  | [], y, hc, hy, _ => by
    have := hint _ _ (List.isChain_cons_cons.1 hc).1 hy
    intro w hw; simp at hw; rcases hw with rfl | rfl
    · rfl
    · exact this
  | m :: M, y, hc, hy, hM => by
    rw [List.cons_append, List.isChain_cons_cons] at hc
    have hm : blk m = blk y := hint _ _ hc.1 hy
    have ih := run_blk emb blk hint z R M m hc.2 (hM m (by simp)) (fun m' h => hM m' (by simp [h]))
    intro w hw
    rcases hw with rfl | hw | rfl
    · rfl
    · rcases List.mem_cons.1 hw with rfl | hw
      · exact hm
      · rw [← hm]; exact ih w (Or.inr (Or.inl hw))
    · rw [← hm]; exact ih w (Or.inr (Or.inr rfl))

theorem galt_proj {β : Type*} (A : Fin k → V → V → Prop) (G : Fin k → W → W → Prop)
    (emb : V → Option W) (blk : V → β)
    (h3 : ∀ a b : Option (Fin k), ∃ c : Fin k, a ≠ some c ∧ b ≠ some c)
    (hsymm : ∀ c x y, A c x y → A c y x)
    (hedge : ∀ c x y p q, A c x y → emb x = some p → emb y = some q → G c p q)
    (hint : ∀ c x y, A c x y → emb x = none → blk y = blk x)
    (hcorner : ∀ x y p q, emb x = some p → emb y = some q → x ≠ y → blk x = blk y →
      (∃ m, emb m = none ∧ blk m = blk x) → ∀ c, G c p q) :
    ∀ (N : ℕ) (P : List V) (p : Option (Fin k)), P.length ≤ N → P.Nodup → GAlt A p P →
      (∀ x ∈ P.head?, emb x ≠ none) → (∀ x ∈ P.getLast?, emb x ≠ none) →
      GAlt G p (P.filterMap emb) ∧
      ∀ m ∈ P, emb m = none → ∃ x ∈ P, ∃ z ∈ P, x ≠ z ∧ blk x = blk m ∧ blk z = blk m ∧
        ∃ p q, emb x = some p ∧ emb z = some q ∧ [p, q] <:+: P.filterMap emb := by
  intro N
  induction N with
  | zero =>
    intro P p hlen _ _ _ _
    rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hlen)]
    exact ⟨trivial, by simp⟩
  | succ N ih =>
    intro P p hlen hnd hP hh hl
    match P, hlen, hnd, hP, hh, hl with
    | [], _, _, _, _, _ => exact ⟨trivial, by simp⟩
    | [x], _, _, _, hh, _ =>
      refine ⟨?_, ?_⟩
      · rw [List.filterMap_cons]; cases emb x <;> exact trivial
      · intro m hm hm'; simp at hm; subst hm; exact absurd hm' (hh m rfl)
    | x :: y :: rest, hlen, hnd, ⟨c1, hp1, hA1, hrest⟩, hh, hl =>
      obtain ⟨p0, hp0⟩ := Option.ne_none_iff_exists'.mp (hh x rfl)
      have hlast : ∀ z ∈ (y :: rest).getLast?, emb z ≠ none := by
        intro z hz; apply hl; rw [List.getLast?_cons_cons]; exact hz
      cases hy : emb y with
      | some q =>
        have IH := ih (y :: rest) (some c1) (by simp at hlen ⊢; omega) hnd.of_cons hrest
          (by simp [hy]) hlast
        have hfm : (x :: y :: rest).filterMap emb = p0 :: q :: rest.filterMap emb := by
          simp [hp0, hy]
        have hfm' : (y :: rest).filterMap emb = q :: rest.filterMap emb := by
          simp [hy]
        rw [hfm]; rw [hfm'] at IH
        refine ⟨⟨c1, hp1, hedge _ _ _ _ _ hA1 hp0 hy, IH.1⟩, ?_⟩
        intro m hm hmn
        rcases List.mem_cons.1 hm with rfl | hm
        · rw [hp0] at hmn; cases hmn
        · obtain ⟨x', hx', z', hz', hne, hb1, hb2, p', q', he1, he2, hinf⟩ := IH.2 m hm hmn
          exact ⟨x', List.mem_cons_of_mem _ hx', z', List.mem_cons_of_mem _ hz', hne, hb1, hb2,
            p', q', he1, he2, hinf.trans (List.infix_cons (List.infix_refl _))⟩
      | none =>
        have hne : rest ≠ [] := by
          rintro rfl; exact hl y (by simp) hy
        have hlast' : ∀ z ∈ rest.getLast?, emb z ≠ none := by
          intro z hz; apply hlast; rw [getLast?_cons_ne hne]; exact hz
        obtain ⟨M, z, R, rfl, hM, hz⟩ := split_first emb rest hne hlast'
        obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.mp hz
        have hch := galt_chain _ _ hrest
        have hrun := run_blk (R' := fun u v => ∃ c, A c u v) emb blk
          (fun x y ⟨c, h⟩ hx => hint c x y h hx) z R M y hch hy hM
        have hbz : blk z = blk y := hrun z (Or.inr (Or.inr rfl))
        have hbx : blk x = blk y := hint c1 y x (hsymm _ _ _ hA1) hy
        have hxz : x ≠ z := by
          rintro rfl
          exact (List.nodup_cons.1 hnd).1 (by simp)
        have hG : ∀ c, G c p0 r :=
          hcorner x z p0 r hp0 hr hxz (by rw [hbx, hbz]) ⟨y, hy, hbx.symm⟩
        obtain ⟨q, hq⟩ := galt_append_right (y :: M) (z :: R) (by simpa using hrest)
        obtain ⟨d, hd⟩ := galt_recolour hq
        obtain ⟨c, hpc, hdc⟩ := h3 p d
        have hnd' : (z :: R).Nodup :=
          hnd.of_cons.of_cons.sublist (List.sublist_append_right M _)
        have IH := ih (z :: R) (some c) (by simp at hlen ⊢; omega) hnd' (hd c hdc)
          (by simp [hr]) (by
            intro w hw; apply hl
            rw [List.getLast?_cons_cons, getLast?_cons_ne (by simp),
              List.getLast?_append_of_ne_nil _ (by simp)]
            exact hw)
        have hMnil : M.filterMap emb = [] := List.filterMap_eq_nil_iff.2 hM
        have hfm : (x :: y :: (M ++ z :: R)).filterMap emb = p0 :: r :: R.filterMap emb := by
          simp [hp0, hy, hMnil, List.filterMap_append, hr]
        have hfm' : (z :: R).filterMap emb = r :: R.filterMap emb := by
          simp [hr]
        rw [hfm]; rw [hfm'] at IH
        refine ⟨⟨c, hpc, hG c, IH.1⟩, ?_⟩
        intro m hm hmn
        have hm' : m = x ∨ (m = y ∨ m ∈ M) ∨ m ∈ z :: R := by
          simp only [List.mem_cons, List.mem_append] at hm ⊢; tauto
        rcases hm' with rfl | hm' | hm'
        · rw [hp0] at hmn; cases hmn
        · have hbm : blk m = blk y := by
            rcases hm' with rfl | hm'
            · rfl
            · exact hrun m (Or.inr (Or.inl hm'))
          refine ⟨x, by simp, z, by simp, hxz, by rw [hbx, hbm], by rw [hbz, hbm], p0, r, hp0, hr, ?_⟩
          exact (List.prefix_append [p0, r] (R.filterMap emb)).isInfix
        · obtain ⟨x', hx', z', hz', hne', hb1, hb2, p', q', he1, he2, hinf⟩ := IH.2 m hm' hmn
          refine ⟨x', ?_, z', ?_, hne', hb1, hb2, p', q', he1, he2,
            hinf.trans (List.infix_cons (List.infix_refl _))⟩
          · simp only [List.mem_cons, List.mem_append] at hx' ⊢; tauto
          · simp only [List.mem_cons, List.mem_append] at hz' ⊢; tauto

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

theorem ladj_ne {P : List ℕ} (hP : P.Nodup) {a b : ℕ} (h : ladj P a b) : a ≠ b := by
  rcases h with h | h
  · exact pair_ne hP h
  · exact fun e => pair_ne hP h e.symm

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
theorem three_cols (hk : 3 ≤ k) (a b : Option (Fin k)) : ∃ c : Fin k, a ≠ some c ∧ b ≠ some c := by
  let c0 : Fin k := ⟨0, by omega⟩
  let c1 : Fin k := ⟨1, by omega⟩
  let c2 : Fin k := ⟨2, by omega⟩
  by_cases h0 : a ≠ some c0 ∧ b ≠ some c0
  · exact ⟨c0, h0⟩
  by_cases h1 : a ≠ some c1 ∧ b ≠ some c1
  · exact ⟨c1, h1⟩
  refine ⟨c2, ?_, ?_⟩ <;> intro e <;> subst e <;> simp_all [c0, c1, c2, Fin.ext_iff]

theorem filterMap_of_some {α β : Type*} {f : α → Option β} {g : α → β} :
    ∀ {l : List α}, (∀ x ∈ l, f x = some (g x)) → l.filterMap f = l.map g
  | [], _ => rfl
  | x :: l, h => by
    rw [List.filterMap_cons, h x (by simp), List.map_cons, filterMap_of_some (fun y hy => h y (by simp [hy]))]

theorem slot_adj {D : Blk k} (hD : IsDoor D) (c : Fin k) : blkAdj D c 1 2 ∧ blkAdj D c 2 1 :=
  ⟨Or.inl (hD.2.2.2.2.1 c), Or.inr (hD.2.2.2.2.1 c)⟩

theorem door_col {D : Blk k} (hD : IsDoor D) {c : Fin k} (h : blkAdj D c 0 1) : c.val = 0 := by
  by_contra hc; exact hD.2.2.2.2.2.1 c hc h

theorem g3_of_blk {D : Blk k} (hD : IsDoor D) {p : Option (Fin k)} {l : List ℕ} (hnd : l.Nodup)
    (h : GAlt (blkAdj D) p l) (hh : l.head? = some 0) (hl : l.getLast? = some (D.size - 1))
    (hu : UsesEdge l 1 2) : [0, 1, 2] <+: l := by
  refine hD.2.2.2.2.2.2 l ⟨hnd, (nalt_iff _ _ _).2 ?_⟩ hh hl hu
  have := galt_cmap (A := blkAdj D) (B := plusAdj D) Fin.castSucc (Fin.castSucc_injective k)
    (fun c x y h => by simpa [plusAdj, blkAdj] using h) none l (galt_none h)
  simpa using this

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

omit hB in
theorem outside_count {P : List ℕ} (hnd : P.Nodup) (hb : 2 ≤ B.size)
    (hlt : ∀ x ∈ P, x < (subst D B).size) (hout : ∀ x ∈ P, ¬ (1 ≤ x ∧ x ≤ B.size)) :
    P.length ≤ D.size - 2 := by
  have h4 := hD.2.1
  have := len_le_gap hnd (a := 1) (w := B.size) (N := (subst D B).size)
    (by rw [subst_size]; omega) (fun x hx => ⟨hlt x hx, by have := hout x hx; omega⟩)
  rw [subst_size] at this; omega

/-- A path of D[B] with both ends outside B that meets an inner vertex of B crosses B. -/
theorem door_cross {p : Option (Fin k)} {P : List ℕ} (hnd : P.Nodup)
    (hP : GAlt (blkAdj (subst D B)) p P) (hh : ∀ y ∈ P.head?, ¬ (1 ≤ y ∧ y ≤ B.size))
    (hl : ∀ y ∈ P.getLast?, ¬ (1 ≤ y ∧ y ≤ B.size)) {x : ℕ} (hx : x ∈ P)
    (hxi : 2 ≤ x ∧ x + 1 ≤ B.size) :
    ∃ s M t κ κ', P = s ++ κ :: (M ++ κ' :: t) ∧
      ((κ = 1 ∧ κ' = B.size) ∨ (κ = B.size ∧ κ' = 1)) ∧
      (∀ y ∈ M, 2 ≤ y ∧ y + 1 ≤ B.size) ∧ (∀ y ∈ s, ¬ (1 ≤ y ∧ y ≤ B.size)) ∧
      (∀ y ∈ t, ¬ (1 ≤ y ∧ y ≤ B.size)) := by
  obtain ⟨s, M, t, κ, κ', e, hor, -, hMi, hs, ht⟩ :=
    cross (Adj := fun x y => ∃ c, blkAdj (subst D B) c x y)
      (inA := fun x => decide (1 ≤ x ∧ x ≤ B.size)) (κ₁ := 1) (κ₂ := B.size)
      (fun x y h hx hy => sub_hout hD hB h hx hy) (fun x y h hx hy => sub_hin hD hB h hx hy)
      hnd (galt_chain _ _ hP) (fun y hy => by simpa using hh y hy) (fun y hy => by simpa using hl y hy)
      hx (by simp; omega) (by omega) (by omega)
  refine ⟨s, M, t, κ, κ', e, hor, fun y hy => ?_, fun y hy => by simpa using hs y hy,
    fun y hy => by simpa using ht y hy⟩
  have := hMi y hy; simp at this; omega

omit hD hB in
theorem piS_inj {b x y : ℕ} (hx : ¬ (2 ≤ x ∧ x + 1 ≤ b)) (hy : ¬ (2 ≤ y ∧ y + 1 ≤ b))
    (e : piS b x = piS b y) : x = y := by
  unfold piS at e; split_ifs at e <;> omega

omit hD hB in
theorem piS_b {b : ℕ} (hb : 2 ≤ b) : piS b b = 2 := by unfold piS; split_ifs <;> omega

/-- The projection of a crossing path to D (the crossing replaced by the slot). -/
theorem door_proj (hk : 3 ≤ k) {p : Option (Fin k)} {s M t : List ℕ} {κ κ' : ℕ}
    (hnd : (s ++ κ :: (M ++ κ' :: t)).Nodup)
    (hP : GAlt (blkAdj (subst D B)) p (s ++ κ :: (M ++ κ' :: t)))
    (hor : (κ = 1 ∧ κ' = B.size) ∨ (κ = B.size ∧ κ' = 1))
    (hMi : ∀ y ∈ M, 2 ≤ y ∧ y + 1 ≤ B.size) (hs : ∀ y ∈ s, ¬ (1 ≤ y ∧ y ≤ B.size))
    (ht : ∀ y ∈ t, ¬ (1 ≤ y ∧ y ≤ B.size)) (hs0 : s ≠ []) (ht0 : t ≠ []) :
    GAlt (blkAdj D) p (s.map (piS B.size) ++ piS B.size κ :: piS B.size κ' :: t.map (piS B.size)) := by
  have hb := hB.1
  let emb : ℕ → Option ℕ := fun x => if 2 ≤ x ∧ x + 1 ≤ B.size then none else some (piS B.size x)
  let blk : ℕ → Bool := fun x => decide (1 ≤ x ∧ x ≤ B.size)
  have hcor : ∀ x y, ¬ (2 ≤ x ∧ x + 1 ≤ B.size) → ¬ (2 ≤ y ∧ y + 1 ≤ B.size) → 1 ≤ x →
      x ≤ B.size → 1 ≤ y → y ≤ B.size → x ≠ y → ∀ c, blkAdj D c (piS B.size x) (piS B.size y) := by
    intro x y hx hy h1 h2 h3 h4 hne c
    have ex : (x = 1 ∧ y = B.size) ∨ (x = B.size ∧ y = 1) := by omega
    rcases ex with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [piS_b hb]; simpa [piS] using (slot_adj hD c).1
    · rw [piS_b hb]; simpa [piS] using (slot_adj hD c).2
  have hedge : ∀ c x y p q, blkAdj (subst D B) c x y → emb x = some p → emb y = some q →
      blkAdj D c p q := by
    intro c x y p q hA hx hy
    simp only [emb] at hx hy
    split_ifs at hx hy with h1 h2
    cases hx; cases hy
    rcases subst_edge hD hB hA with h | ⟨-, -, -, h⟩
    · have := ladj_ne (nodup_path hB c) h.2.2.2.2
      exact hcor x y h1 h2 h.1 h.2.1 h.2.2.1 h.2.2.2.1 (by omega) c
    · exact h
  have hint : ∀ c x y, blkAdj (subst D B) c x y → emb x = none → blk y = blk x := by
    intro c x y hA hx
    simp only [emb] at hx
    split_ifs at hx with h1
    rcases subst_edge hD hB hA with h | ⟨h, -, -, -⟩
    · simp only [blk, decide_eq_decide]; omega
    · exact absurd h1 h
  have hcorner : ∀ x y p q, emb x = some p → emb y = some q → x ≠ y → blk x = blk y →
      (∃ m, emb m = none ∧ blk m = blk x) → ∀ c, blkAdj D c p q := by
    intro x y p q hx hy hne hbl ⟨m, hm, hbm⟩ c
    simp only [emb] at hx hy hm
    split_ifs at hx hy hm with h1 h2 h3
    cases hx; cases hy
    simp only [blk, decide_eq_decide] at hbl hbm
    exact hcor x y h1 h2 (by omega) (by omega) (by omega) (by omega) hne c
  obtain ⟨z, s', rfl⟩ := List.exists_cons_of_ne_nil hs0
  have hlast : ((z :: s') ++ κ :: (M ++ κ' :: t)).getLast? = t.getLast? := by
    rw [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_cons,
      List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_cons,
      List.getLast?_eq_some_getLast ht0]; rfl
  have proj := (galt_proj (blkAdj (subst D B)) (blkAdj D) emb blk (three_cols hk)
    (fun c x y h => blkAdj_symm h) hedge hint hcorner _ _ p le_rfl hnd hP
    (by
      intro y hy; simp at hy; subst hy
      have := hs z (by simp); simp only [emb]; rw [if_neg (by omega)]; simp)
    (by
      intro y hy; rw [hlast] at hy
      have := ht y (List.mem_of_getLast? hy); simp only [emb]; rw [if_neg (by omega)]; simp)).1
  have hsout : ∀ y ∈ z :: s', emb y = some (piS B.size y) := by
    intro y hy; have := hs y hy; simp only [emb]; rw [if_neg (by omega)]
  have htout : ∀ y ∈ t, emb y = some (piS B.size y) := by
    intro y hy; have := ht y hy; simp only [emb]; rw [if_neg (by omega)]
  have hκn : ¬ (2 ≤ κ ∧ κ + 1 ≤ B.size) := by rcases hor with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  have hκn' : ¬ (2 ≤ κ' ∧ κ' + 1 ≤ B.size) := by rcases hor with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> omega
  have hMn : M.filterMap emb = [] := (List.filterMap_eq_nil_iff).2 (fun y hy => by
    simp only [emb]; rw [if_pos (hMi y hy)])
  have hfm : ((z :: s') ++ κ :: (M ++ κ' :: t)).filterMap emb =
      (z :: s').map (piS B.size) ++ piS B.size κ :: piS B.size κ' :: t.map (piS B.size) := by
    rw [List.filterMap_append, filterMap_of_some hsout, List.filterMap_cons, List.filterMap_append,
      List.filterMap_cons, hMn, filterMap_of_some htout]
    simp only [emb, if_neg hκn, if_neg hκn', List.nil_append]
  rw [← hfm]; exact proj

/-- The core of **Lemma DOOR_k**: a PC u–v path of D[B] meets no inner vertex of B, or it is
`0, 1, (a crossing of B), rest outside` with the door (colour `0` only) as first step. -/
theorem door_core (hk : 3 ≤ k) {p : Option (Fin k)} {P : List ℕ} (hnd : P.Nodup)
    (hP : GAlt (blkAdj (subst D B)) p P) (hh : P.head? = some 0)
    (hl : P.getLast? = some ((subst D B).size - 1)) :
    (∀ x ∈ P, ¬ (2 ≤ x ∧ x + 1 ≤ B.size)) ∨
    (∃ M t c, c.val = 0 ∧ p ≠ some c ∧ P = 0 :: 1 :: (M ++ B.size :: t) ∧
      (∀ y ∈ M, 2 ≤ y ∧ y + 1 ≤ B.size) ∧ (∀ y ∈ t, B.size < y) ∧
      GAlt (blkAdj B) (some c) ((1 :: M ++ [B.size]).map (· - 1))) := by
  have hb := hB.1
  have h4 := hD.2.1
  have hN : (subst D B).size - 1 = D.size + B.size - 3 := by rw [subst_size]; omega
  rw [hN] at hl
  by_cases hint : ∃ x ∈ P, 2 ≤ x ∧ x + 1 ≤ B.size
  swap
  · left; intro x hx h; exact hint ⟨x, hx, h⟩
  right
  obtain ⟨x, hx, hxi⟩ := hint
  obtain ⟨s, M, t, κ, κ', rfl, hor, hMi, hs, ht⟩ := door_cross hD hB hnd hP
    (by intro y hy; rw [hh] at hy; cases hy; omega)
    (by intro y hy; rw [hl] at hy; cases hy; omega) hx hxi
  have hs0 : s ≠ [] := by
    rintro rfl; simp at hh; rcases hor with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  have hlast : (s ++ κ :: (M ++ κ' :: t)).getLast? = (κ' :: t).getLast? := by
    rw [show s ++ κ :: (M ++ κ' :: t) = (s ++ κ :: M) ++ (κ' :: t) by simp,
      List.getLast?_append_of_ne_nil _ (by simp)]
  have ht0 : t ≠ [] := by
    rintro rfl; rw [hlast] at hl; simp at hl; rcases hor with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> omega
  have hPt := door_proj hD hB hk hnd hP hor hMi hs ht hs0 ht0
  set Pt := s.map (piS B.size) ++ piS B.size κ :: piS B.size κ' :: t.map (piS B.size) with hPtdef
  have hlt := elems_lt (subst_isBlock hD hB) ((nalt_iff _ _ _).2 hP) (by simp; omega)
  rw [subst_size] at hlt
  have hndt : Pt.Nodup := by
    have e : Pt = (s ++ κ :: κ' :: t).map (piS B.size) := by simp [hPtdef]
    rw [e]
    refine (hnd.sublist ?_).map_on ?_
    · exact List.Sublist.append (List.Sublist.refl s) (List.Sublist.cons_cons κ
        (List.sublist_append_right M _))
    · intro a ha a' ha' e'
      have hna : ¬ (2 ≤ a ∧ a + 1 ≤ B.size) := by
        simp at ha; rcases ha with ha | rfl | rfl | ha
        · have := hs a ha; omega
        · exact (by rcases hor with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega)
        · exact (by rcases hor with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> omega)
        · have := ht a ha; omega
      have hna' : ¬ (2 ≤ a' ∧ a' + 1 ≤ B.size) := by
        simp at ha'; rcases ha' with ha' | rfl | rfl | ha'
        · have := hs a' ha'; omega
        · exact (by rcases hor with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega)
        · exact (by rcases hor with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> omega)
        · have := ht a' ha'; omega
      exact piS_inj hna hna' e'
  obtain ⟨z, s', rfl⟩ := List.exists_cons_of_ne_nil hs0
  simp at hh; subst hh
  have hpre := g3_of_blk hD hndt hPt (by simp [hPtdef, piS])
    (by
      rw [hlast] at hl
      have : Pt.getLast? = ((κ' :: t).map (piS B.size)).getLast? := by
        rw [hPtdef, show ∀ (A : List ℕ) (a b : ℕ) (C : List ℕ), A ++ a :: b :: C = (A ++ [a]) ++ (b :: C)
          by intros; simp, List.getLast?_append_of_ne_nil _ (by simp), List.map_cons]
      rw [this, List.getLast?_map, hl]
      have hN1 : D.size + B.size - 3 ≠ 0 := by omega
      have hN2 : D.size + B.size - 3 ≠ 1 := by omega
      have hN3 : ¬ D.size + B.size - 3 ≤ B.size := by omega
      simp [piS, hN1, hN2, hN3]; omega)
    (by
      rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left; rw [hPtdef, piS_b hb]; exact ⟨s'.map (piS B.size) |>.cons (piS B.size 0), t.map (piS B.size),
          by simp [hPtdef, piS]⟩
      · right; rw [hPtdef, piS_b hb]; exact ⟨s'.map (piS B.size) |>.cons (piS B.size 0), t.map (piS B.size),
          by simp [hPtdef, piS]⟩)
  have hs' : s' = [] := by
    cases s' with
    | nil => rfl
    | cons w s'' =>
      exfalso
      have hw := hs w (by simp)
      have : piS B.size w = 1 := by
        simp [hPtdef, List.cons_prefix_cons] at hpre
        exact hpre.2.1.symm
      unfold piS at this; split_ifs at this <;> omega
  subst hs'
  have hκ1 : κ = 1 := by
    have : piS B.size κ = 1 := by
      simp [hPtdef, List.cons_prefix_cons] at hpre
      exact hpre.2.1.symm
    rcases hor with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · rfl
    · rw [piS_b hb] at this; omega
  have hκ' : κ' = B.size := by
    rcases hor with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · omega
  subst hκ1; subst hκ'
  obtain ⟨c, hpc, hc01, hrest⟩ := hP
  have hc0 : c.val = 0 := by
    rcases subst_edge hD hB hc01 with h | ⟨-, -, -, h⟩
    · omega
    · exact door_col hD (by simpa [piS] using h)
  refine ⟨M, t, c, hc0, hpc, by simp, hMi, ?_, ?_⟩
  · intro y hy
    have h1 := ht y hy
    have h2 : y ≠ 0 := by
      rintro rfl
      have := (List.nodup_cons.1 hnd).1
      exact this (by simp [hy])
    omega
  · have := galt_append_left (1 :: M ++ [B.size]) t (by simpa using hrest)
    refine sub_inner hD hB ?_ this
    intro y hy; simp at hy
    rcases hy with rfl | hy | rfl
    · omega
    · have := hMi y hy; omega
    · omega

/-- **Lemma DOOR_k** (a): c′(D[B]) ≤ |D|. -/
theorem door_cp (hk : 3 ≤ k) : CPLe (subst D B) D.size := by
  intro P hnd ⟨c0, hc0, hP⟩ hh hl
  rw [nalt_iff] at hP
  have hb := hB.1; have h4 := hD.2.1
  rcases door_core hD hB hk hnd hP hh hl with h | ⟨M, t, c, hc, hpc, -, -, -, -⟩
  · by_cases h2 : 2 ≤ P.length
    · have hlt := elems_lt (subst_isBlock hD hB) ((nalt_iff _ _ _).2 hP) h2
      have := len_le_gap hnd (a := 2) (w := B.size - 2) (N := (subst D B).size)
        (by rw [subst_size]; omega) (fun x hx => ⟨hlt x hx, by have := h x hx; omega⟩)
      rw [subst_size] at this; omega
    · omega
  · exact absurd (congrArg some (Fin.ext (by rw [hc, hc0]))) hpc

/-- **Lemma DOOR_k** (b): c(D[B]) ≤ max(|D|, |D| − 2 + c′(B)). -/
theorem door_c (hk : 3 ≤ k) {c' : ℕ} (hc' : CPLe B c') :
    CLe (subst D B) (max D.size (D.size - 2 + c')) := by
  intro P ⟨hnd, hP⟩ hh hl
  rw [nalt_iff] at hP
  have hb := hB.1; have h4 := hD.2.1
  rcases door_core hD hB hk hnd hP hh hl with h | ⟨M, t, c, hc, -, rfl, hM, ht, hin⟩
  · by_cases h2 : 2 ≤ P.length
    · have hlt := elems_lt (subst_isBlock hD hB) ((nalt_iff _ _ _).2 hP) h2
      have := len_le_gap hnd (a := 2) (w := B.size - 2) (N := (subst D B).size)
        (by rw [subst_size]; omega) (fun x hx => ⟨hlt x hx, by have := h x hx; omega⟩)
      rw [subst_size] at this; omega
    · omega
  · have hlt := elems_lt (subst_isBlock hD hB) ((nalt_iff _ _ _).2 hP) (by simp)
    have hsub1 : (1 :: M ++ [B.size]).Sublist (0 :: 1 :: (M ++ B.size :: t)) := by
      have : (1 :: M ++ [B.size]).Sublist (1 :: (M ++ B.size :: t)) := by
        simpa using (List.Sublist.append (List.Sublist.refl (1 :: M))
          (List.Sublist.cons_cons B.size (List.nil_sublist t)))
      exact this.cons 0
    have hnd1 : ((1 :: M ++ [B.size]).map (· - 1)).Nodup := by
      refine (hnd.sublist hsub1).map_on (fun a ha a' ha' e => ?_)
      have h1 : 1 ≤ a := by
        simp at ha; rcases ha with rfl | ha | rfl
        · omega
        · have := hM a ha; omega
        · omega
      have h2 : 1 ≤ a' := by
        simp at ha'; rcases ha' with rfl | ha' | rfl
        · omega
        · have := hM a' ha'; omega
        · omega
      omega
    have hQ := hc' _ hnd1 ⟨c, hc, (nalt_iff _ _ _).2 hin⟩ (by simp) (by simp)
    have hsub2 : (0 :: t).Sublist (0 :: 1 :: (M ++ B.size :: t)) := by
      refine List.Sublist.cons_cons 0 ?_
      exact (List.sublist_append_right (M ++ [B.size]) t).trans (by simp)
    have hout := outside_count hD (P := 0 :: t) (hnd.sublist hsub2) hb
      (fun x hx => hlt x (hsub2.subset hx))
      (fun x hx => by
        simp at hx; rcases hx with rfl | hx
        · omega
        · have := ht x hx; omega)
    simp only [List.length_map, List.length_cons, List.length_append, List.length_singleton] at hQ hout
    simp only [List.length_cons, List.length_append]
    omega

end Sub
end DK
end RhoMinK

open RhoMinK in
theorem solution (k : ℕ) (hk : 3 ≤ k) (D B : Blk k) (hD : IsDoor D) (hB : IsBlock B) :
    IsBlock (subst D B) ∧ CPLe (subst D B) D.size ∧
    (∀ c' : ℕ, CPLe B c' → CLe (subst D B) (max D.size (D.size - 2 + c'))) :=
  ⟨DK.subst_isBlock hD hB, DK.door_cp hD hB hk, fun _ hc' => DK.door_c hD hB hk hc'⟩
