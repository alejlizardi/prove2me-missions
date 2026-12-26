import Definitions.Def_RhoMinK_Door
import Definitions.Def_RhoMinK_Block
import Theorems.Thm_RhoMinK_phi_inner_slot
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

theorem galt_mid {A : Fin k → V → V → Prop} {p : Option (Fin k)} {x y z : V} :
    ∀ (s r : List V), GAlt A p (s ++ x :: y :: z :: r) →
      ∃ c₁ c₂, c₁ ≠ c₂ ∧ A c₁ x y ∧ A c₂ y z := by
  intro s r h
  obtain ⟨q, hq⟩ := galt_append_right s _ h
  obtain ⟨c₁, -, h1, c₂, h2, h3, -⟩ := hq
  exact ⟨c₁, c₂, fun e => h2 (by rw [e]), h1, h3⟩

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

theorem nodup_mid_not_mem {x : α} {s Q t : List α} (hnd : (s ++ Q ++ t).Nodup) (hx : x ∈ Q) :
    x ∉ s ∧ x ∉ t := by
  rw [List.nodup_append, List.nodup_append] at hnd
  refine ⟨fun hs => ?_, fun ht => ?_⟩
  · exact hnd.1.2.2 x hs x hx rfl
  · exact hnd.2.2 x (List.mem_append_right _ hx) x ht rfl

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

theorem ladj_ne {P : List ℕ} (hP : P.Nodup) {a b : ℕ} (h : ladj P a b) : a ≠ b := by
  rcases h with h | h
  · exact pair_ne hP h
  · exact fun e => pair_ne hP h e.symm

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

theorem door_col {D : Blk k} (hD : IsDoor D) {c : Fin k} (h : blkAdj D c 0 1) : c.val = 0 := by
  by_contra hc; exact hD.2.2.2.2.2.1 c hc h

end DK
end RhoMinK

-- from RhoMinK.Rows.Q_RM_K_8.Phi
namespace RhoMinK
namespace DK
variable {k : ℕ}
/-- The inner copy: D's vertex `0` (u′) becomes `m`, the others keep their names. -/
def iota (m x : ℕ) : ℕ := if x = 0 then m else x

theorem phi_size (D : Blk k) : (phi D).size = 2 * D.size - 1 := rfl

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

theorem plusAdj_symm {j : ℕ} {D : Blk j} {c : Fin (j + 1)} {x y : ℕ} (h : plusAdj D c x y) :
    plusAdj D c y x := by
  unfold plusAdj at h ⊢
  split_ifs at h ⊢ with hc
  · exact ladj_symm h
  · obtain ⟨⟨c0, h0, h1⟩, h2⟩ := h
    exact ⟨⟨c0, h0, ladj_symm h1⟩, by tauto⟩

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

/-- π: the outer vertices back to D° (u′ = m ↦ x₀° = 1, s = m + 1 ↦ x₁° = 2). -/
def piP (m x : ℕ) : ℕ := if x = 0 then 0 else x + 1 - m

/-- G(D°) read with the colours of Φ: colours 0, 1 and the extra colour `k + 1` on the H₁-edges
of D other than the door; colour `c + 1` (c ≥ 1) on D's colour `c`. -/
def Gpull (D : Blk k) (c : Fin (k + 2)) (x y : ℕ) : Prop :=
  if c.val = 0 ∨ c.val = 1 ∨ c.val = k + 1 then
    ladj (List.range D.size) x y ∧ ¬ ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0))
  else ∃ c' : Fin k, c'.val + 1 = c.val ∧ ladj (D.path c') x y

section G3
variable {D : Blk k} (hD : IsDoor D)
include hD
theorem gpull_of {c : Fin (k + 2)} {c' : Fin k} (hc : c.val = c'.val + 1) {p q : ℕ}
    (h : ladj (D.path c') p q) (hnd : ¬ ((p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0))) : Gpull D c p q := by
  unfold Gpull
  split_ifs with hS
  · have hc0 : c'.val = 0 := by omega
    rw [hD.2.2.2.1 c' hc0] at h
    exact ⟨h, hnd⟩
  · exact ⟨c', hc.symm, h⟩

theorem gpull_R {c : Fin (k + 2)} (hc : c.val = 0 ∨ c.val = k + 1) {p q : ℕ}
    (h : ladj (List.range D.size) p q) (hnd : ¬ ((p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0))) :
    Gpull D c p q := by
  unfold Gpull
  rw [if_pos (by omega)]
  exact ⟨h, hnd⟩

theorem gpull_slot (c : Fin (k + 2)) : Gpull D c 1 2 ∧ Gpull D c 2 1 := by
  have h4 := hD.2.1
  unfold Gpull
  split_ifs with hS
  · have h12 : [1, 2] <:+: List.range D.size := range_pair (n := D.size) (a := 1) (by omega)
    exact ⟨⟨Or.inl h12, by simp⟩, ⟨Or.inr h12, by simp⟩⟩
  · have hc : c.val - 1 < k := by omega
    have h12 := hD.2.2.2.2.1 ⟨c.val - 1, hc⟩
    exact ⟨⟨⟨c.val - 1, hc⟩, by simp; omega, Or.inl h12⟩, ⟨⟨c.val - 1, hc⟩, by simp; omega, Or.inr h12⟩⟩

theorem phi_out {c : Fin (k + 2)} {x y : ℕ} (h : plusAdj (phi D) c x y)
    (hδ : ¬ ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0))) (hx : 1 ≤ x ∧ x ≤ D.size)
    (hy : ¬ (1 ≤ y ∧ y ≤ D.size)) : x = D.size ∨ x = D.size - 1 := by
  have h4 := hD.2.1
  rcases phiM hD h with ⟨-, hR⟩ | ⟨-, hR, -⟩ | ⟨c', -, ⟨a, b, -, ha, hb, hxa, hyb⟩ | hv |
      ⟨a, b, -, ha, hb, hxa, hyb⟩ | ⟨a, -, ha, hxy⟩ | ⟨a, -, ha3, ha, hxy⟩⟩ <;> omega

theorem phi_col0 {c : Fin (k + 2)} (h : plusAdj (phi D) c 0 D.size) : c.val = 1 := by
  have h4 := hD.2.1
  rcases phiM hD h with ⟨-, hR⟩ | ⟨-, hR, -⟩ | ⟨c', hc, ⟨a, b, -, ha, hb, hxa, hyb⟩ | hv |
      ⟨a, b, -, ha, hb, hxa, hyb⟩ | ⟨a, hab, ha, hxy⟩ | ⟨a, -, ha3, ha, hxy⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · have a0 : a = 0 := by omega
    subst a0
    have := door_col hD (c := c') hab
    omega
  · omega

theorem phi_col1 {c : Fin (k + 2)} (h : plusAdj (phi D) c D.size 1) : c.val = 1 := by
  have h4 := hD.2.1
  rcases phiM hD h with ⟨-, hR⟩ | ⟨-, hR, -⟩ | ⟨c', hc, ⟨a, b, hab, ha, hb, hxa, hyb⟩ | hv |
      ⟨a, b, -, ha, hb, hxa, hyb⟩ | ⟨a, -, ha, hxy⟩ | ⟨a, -, ha3, ha, hxy⟩⟩
  · omega
  · omega
  · have a0 : a = 0 := by omega
    have b1 : b = 1 := by omega
    subst a0; subst b1
    have := door_col hD (c := c') hab
    omega
  · omega
  · omega
  · omega
  · omega

theorem phi_hint {c : Fin (k + 2)} {x y : ℕ} (h : plusAdj (phi D) c x y)
    (hδ : ¬ ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0))) (hx : 1 ≤ x ∧ x + 1 ≤ D.size) :
    1 ≤ y ∧ y ≤ D.size + 1 := by
  have h4 := hD.2.1
  rcases phiM hD h with ⟨-, hR⟩ | ⟨-, hR, -⟩ | ⟨c', -, ⟨a, b, -, ha, hb, hxa, hyb⟩ | hv |
      ⟨a, b, -, ha, hb, hxa, hyb⟩ | ⟨a, -, ha, hxy⟩ | ⟨a, -, ha3, ha, hxy⟩⟩ <;> omega

theorem phi_zero {c : Fin (k + 2)} {w : ℕ} (h : plusAdj (phi D) c 0 w) (hw1 : w ≠ 1)
    (hwm : w ≠ D.size) : D.size + 2 ≤ w := by
  have h4 := hD.2.1
  rcases phiM hD h with ⟨-, hR⟩ | ⟨-, hR, -⟩ | ⟨c', -, ⟨a, b, -, ha, hb, hxa, hyb⟩ | hv |
      ⟨a, b, hab, ha, hb, hxa, hyb⟩ | ⟨a, -, ha, hxy⟩ | ⟨a, -, ha3, ha, hxy⟩⟩
  · omega
  · omega
  · omega
  · omega
  · by_cases hb0 : b = 0
    · have a0 : a = 0 := by omega
      subst a0; subst hb0
      exact absurd rfl (ladj_ne (nodup_path hD.2.2.1 c') hab)
    · omega
  · omega
  · omega

theorem phi_hedge {c : Fin (k + 2)} {x y : ℕ} (h : plusAdj (phi D) c x y)
    (hδ : ¬ ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)))
    (h0m : ¬ ((x = 0 ∧ y = D.size) ∨ (x = D.size ∧ y = 0)))
    (hx : ¬ (1 ≤ x ∧ x + 1 ≤ D.size)) (hy : ¬ (1 ≤ y ∧ y + 1 ≤ D.size)) :
    Gpull D c (piP D.size x) (piP D.size y) := by
  have h4 := hD.2.1
  have hpi : ∀ z, D.size ≤ z → piP D.size z = z + 1 - D.size := fun z hz => by
    unfold piP; split_ifs <;> omega
  rcases phiM hD h with ⟨hc, hR⟩ | ⟨hc, hR, -⟩ | ⟨c', hc, ⟨a, b, hab, ha, hb, hxa, hyb⟩ | hv |
      ⟨a, b, hab, ha, hb, hxa, hyb⟩ | ⟨a, hab, ha, hxy⟩ | ⟨a, hab, ha3, ha, hxy⟩⟩
  · rw [hpi x (by omega), hpi y (by omega)]
    refine gpull_R hD (Or.inl hc) ?_ (by omega)
    rcases hR.1 with e | e
    · subst e; left
      have := range_pair (n := D.size) (a := x + 1 - D.size) (by omega)
      rwa [show x + 1 - D.size + 1 = x + 1 + 1 - D.size by omega] at this
    · subst e; right
      have := range_pair (n := D.size) (a := y + 1 - D.size) (by omega)
      rwa [show y + 1 - D.size + 1 = y + 1 + 1 - D.size by omega] at this
  · rw [hpi x (by omega), hpi y (by omega)]
    refine gpull_R hD (Or.inr hc) ?_ (by omega)
    rcases hR.1 with e | e
    · subst e; left
      have := range_pair (n := D.size) (a := x + 1 - D.size) (by omega)
      rwa [show x + 1 - D.size + 1 = x + 1 + 1 - D.size by omega] at this
    · subst e; right
      have := range_pair (n := D.size) (a := y + 1 - D.size) (by omega)
      rwa [show y + 1 - D.size + 1 = y + 1 + 1 - D.size by omega] at this
  · have a0 : a = 0 := by omega
    have b0 : b = 0 := by omega
    subst a0; subst b0
    exact absurd rfl (ladj_ne (nodup_path hD.2.2.1 c') hab)
  · omega
  · have ex : piP D.size x = a := by unfold piP; split_ifs <;> omega
    have ey : piP D.size y = b := by unfold piP; split_ifs <;> omega
    rw [ex, ey]
    exact gpull_of hD hc hab (by omega)
  · rcases hxy with ⟨a0, hxy⟩ | ⟨ha3, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · omega
    · rw [hpi _ (by omega), hpi _ le_rfl]
      rw [show a + (D.size - 1) + 1 - D.size = a by omega, show D.size + 1 - D.size = 1 by omega]
      exact gpull_of hD hc hab (by omega)
    · rw [hpi _ le_rfl, hpi _ (by omega)]
      rw [show a + (D.size - 1) + 1 - D.size = a by omega, show D.size + 1 - D.size = 1 by omega]
      exact gpull_of hD hc (ladj_symm hab) (by omega)
  · rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hpi _ (by omega), hpi _ (by omega)]
      rw [show a + (D.size - 1) + 1 - D.size = a by omega, show D.size + 1 + 1 - D.size = 2 by omega]
      exact gpull_of hD hc hab (by omega)
    · rw [hpi _ (by omega), hpi _ (by omega)]
      rw [show a + (D.size - 1) + 1 - D.size = a by omega, show D.size + 1 + 1 - D.size = 2 by omega]
      exact gpull_of hD hc (ladj_symm hab) (by omega)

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

theorem infix_mid {α : Type*} {s Q t : List α} {x y : α} (hnd : (s ++ Q ++ t).Nodup)
    (h : [x, y] <:+: s ++ Q ++ t) (hx : x ∈ Q) (hy : y ∈ Q) : [x, y] <:+: Q := by
  have n1 := nodup_mid_not_mem hnd hx
  have n2 := nodup_mid_not_mem hnd hy
  rw [List.append_assoc] at h
  rcases pair_infix_append h with h | h | ⟨h1, -⟩
  · exact absurd (pair_mem h).1 n1.1
  · rcases pair_infix_append h with h | h | ⟨-, h2⟩
    · exact h
    · exact absurd (pair_mem h).2 n2.2
    · exact absurd (List.mem_of_mem_head? h2) n2.2
  · exact absurd (List.mem_of_getLast? h1) n1.1

theorem getLast?_filterMap {α β : Type*} {f : α → Option β} {l : List α} {x : α} {y : β}
    (hl : l.getLast? = some x) (hf : f x = some y) : (l.filterMap f).getLast? = some y := by
  obtain ⟨l', rfl⟩ := List.getLast?_eq_some_iff.1 hl
  rw [List.filterMap_append, List.filterMap_cons, hf]
  simp

section G3b
variable {D : Blk k} (hD : IsDoor D)
include hD
theorem dpath0 : D.path ⟨0, by have := hD.1; omega⟩ = List.range D.size := hD.2.2.2.1 _ rfl

/-- **Step 2 of R2.9**: a PC u′–v′ path of G⁺(Φ(D)) inside the inner copy through the slot begins
u′, x₀′ (by (G3) of D′, after recolouring the H₁-chains). -/
theorem step2 {M : List ℕ} (hMi : ∀ y ∈ M, 1 ≤ y ∧ y + 2 ≤ D.size)
    (hnd : (D.size :: (M ++ [D.size - 1])).Nodup)
    (hP : GAlt (plusAdj (phi D)) none (D.size :: (M ++ [D.size - 1])))
    (hu : UsesEdge (D.size :: (M ++ [D.size - 1])) 1 2) : ∃ r, M = 1 :: r :=
  RhoMinK.phi_inner_slot k D hD M hMi ((npc_iff _ _).2 ⟨hnd, hP⟩) hu

/-- **Proposition PHI**, (G3). -/
theorem phi_G3 : G3 (phi D) := by
  have h4 := hD.2.1
  have hk2 := hD.1
  intro P hP hh hl hu
  rw [phi_size] at hl
  have hl' : P.getLast? = some (2 * D.size - 2) := by rw [hl]; congr 1
  by_contra hnot
  rw [npc_iff] at hP
  have hsymm : ∀ c x y, plusAdj (phi D) c x y → plusAdj (phi D) c y x :=
    fun c x y h => plusAdj_symm h
  -- Step 1: the door {u, x₀′} is not used
  have hδ : ∀ x y, [x, y] <:+: P → ¬ ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)) := by
    rintro x y hxy (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · obtain ⟨r, rfl⟩ := head_pair hP.1 hh hxy
      apply hnot
      rcases hu with h | h
      · have := second_pair hP.1 h
        obtain ⟨r', rfl⟩ : ∃ r', r = 2 :: r' := by
          cases r with
          | nil => cases this
          | cons z r' => simp at this; subst this; exact ⟨r', rfl⟩
        exact ⟨r', rfl⟩
      · have := second_pair' hP.1 h; omega
    · exact head_pair' hP.1 hh hxy
  have h1P : 1 ∈ P := by rcases hu with h | h; exact (pair_mem h).1; exact (pair_mem h).2
  have h2P : 2 ∈ P := by rcases hu with h | h; exact (pair_mem h).2; exact (pair_mem h).1
  -- Step 2 (and the beginning of Step 3): the edge {u, u′} is not used
  have hm0 : ∀ x y, [x, y] <:+: P → ¬ ((x = 0 ∧ y = D.size) ∨ (x = D.size ∧ y = 0)) := by
    rintro x y hxy (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · obtain ⟨r, hr⟩ := head_pair hP.1 hh hxy
      have hP1 : GAlt (fun c x y => plusAdj (phi D) c x y ∧ ¬ ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)))
          none P := galt_mono_on hP.2 (fun c x y hxy h => ⟨h, hδ x y hxy⟩)
      obtain ⟨s, M, t, κ, κ', hdec, hor, h1M, hMi, hs, ht⟩ :=
        cross (Adj := fun x y => ∃ c, plusAdj (phi D) c x y ∧ ¬ ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)))
          (inA := fun x => decide (1 ≤ x ∧ x ≤ D.size)) (κ₁ := D.size) (κ₂ := D.size - 1)
          (fun x y ⟨c, h, hd⟩ hx hy => by
            simp at hx hy; exact phi_out hD h hd hx (by omega))
          (fun x y ⟨c, h, hd⟩ hx hy => by
            simp at hx hy; exact phi_out hD (hsymm c x y h) (by tauto) hy (by omega))
          hP.1 (galt_chain _ _ hP1)
          (by intro z hz; rw [hh] at hz; cases hz; simp)
          (by intro z hz; rw [hl'] at hz; cases hz; simp; omega)
          h1P (by simp; omega) (by omega) (by omega)
      -- s = [0], κ = u′
      obtain ⟨z, s', rfl⟩ : ∃ z s', s = z :: s' := by
        cases s with
        | nil => simp [hr] at hdec; rcases hor with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
        | cons z s' => exact ⟨z, s', rfl⟩
      have hs' : s' = [] := by
        cases s' with
        | nil => rfl
        | cons w s'' =>
          rw [hr] at hdec; simp at hdec
          have := hs w (by simp); rw [← hdec.2.1] at this; simp at this; omega
      subst hs'
      rw [hr] at hdec; simp at hdec
      obtain ⟨-, hκ, hrest⟩ := hdec
      have hκ' : κ = D.size := hκ.symm
      have hκ'' : κ' = D.size - 1 := by rcases hor with ⟨-, h⟩ | ⟨h, -⟩ <;> omega
      subst hκ' hκ''
      have hMi' : ∀ y ∈ M, 1 ≤ y ∧ y + 2 ≤ D.size := by
        intro y hy; have := hMi y hy; simp at this; omega
      have hPeq : P = [0] ++ (D.size :: (M ++ [D.size - 1])) ++ t := by rw [hr, hrest]; simp
      have hQ : (D.size :: (M ++ [D.size - 1])) <:+: P := ⟨[0], t, hPeq.symm⟩
      have hnd := hP.1; rw [hPeq] at hnd
      have hmem : ∀ v ∈ P, 1 ≤ v → v ≤ D.size → v ∈ D.size :: (M ++ [D.size - 1]) := by
        intro v hv h1 h2
        rw [hPeq] at hv; simp only [List.mem_append, List.mem_singleton] at hv
        rcases hv with (hv | hv) | hv
        · omega
        · exact hv
        · have := ht v hv; simp at this; omega
      have hu' : UsesEdge (D.size :: (M ++ [D.size - 1])) 1 2 := by
        have m1 := hmem 1 h1P le_rfl (by omega)
        have m2 := hmem 2 h2P (by omega) (by omega)
        rcases hu with h | h
        · rw [hPeq] at h; exact Or.inl (infix_mid hnd h m1 m2)
        · rw [hPeq] at h; exact Or.inr (infix_mid hnd h m2 m1)
      obtain ⟨r', rfl⟩ := step2 hD hMi' (hnd.sublist (hQ.sublist.trans (by rw [hPeq])))
        (galt_infix hP.2 hQ) hu'
      -- P = 0, u′, x₀′, … : two consecutive steps of colour 1
      rw [hr, hrest] at hP
      obtain ⟨c₁, c₂, hne, h1, h2⟩ := galt_mid (x := 0) (y := D.size) (z := 1) [] _ (by simpa using hP.2)
      exact hne (Fin.ext (by rw [phi_col0 hD h1, phi_col1 hD h2]))
    · exact head_pair' hP.1 hh hxy
  -- Step 3: the projection to the outer copy
  have hP2 : GAlt (fun c x y => plusAdj (phi D) c x y ∧ ¬ ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)) ∧
      ¬ ((x = 0 ∧ y = D.size) ∨ (x = D.size ∧ y = 0))) none P :=
    galt_mono_on hP.2 (fun c x y hxy h => ⟨h, hδ x y hxy, hm0 x y hxy⟩)
  let emb : ℕ → Option ℕ := fun x => if 1 ≤ x ∧ x + 1 ≤ D.size then none else some (piP D.size x)
  let blk : ℕ → Bool := fun x => decide (1 ≤ x ∧ x ≤ D.size + 1)
  have hpiP : ∀ x, D.size ≤ x → piP D.size x = x + 1 - D.size := fun x hx => by
    unfold piP; split_ifs <;> omega
  have proj := galt_proj _ (Gpull D) emb blk (three_cols (k := k + 2) (by omega))
    (fun c x y ⟨h, h1, h2⟩ => ⟨hsymm c x y h, by tauto, by tauto⟩)
    (by
      rintro c x y p q ⟨h, h1, h2⟩ hx hy
      simp only [emb] at hx hy
      split_ifs at hx hy with e1 e2
      cases hx; cases hy
      exact phi_hedge hD h h1 h2 e1 e2)
    (by
      rintro c x y ⟨h, h1, -⟩ hx
      simp only [emb] at hx
      split_ifs at hx with e1
      have := phi_hint hD h h1 e1
      simp only [blk, decide_eq_decide]; omega)
    (by
      intro x y p q hx hy hne hbl ⟨m', hm', hbm⟩ c
      simp only [emb] at hx hy hm'
      split_ifs at hx hy hm' with e1 e2 e3
      cases hx; cases hy
      simp only [blk, decide_eq_decide] at hbl hbm
      have hx' : x = D.size ∨ x = D.size + 1 := by omega
      have hy' : y = D.size ∨ y = D.size + 1 := by omega
      rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
      · exact absurd rfl hne
      · rw [hpiP _ le_rfl, hpiP _ (by omega), show D.size + 1 - D.size = 1 by omega,
          show D.size + 1 + 1 - D.size = 2 by omega]
        exact (gpull_slot hD c).1
      · rw [hpiP _ le_rfl, hpiP _ (by omega), show D.size + 1 - D.size = 1 by omega,
          show D.size + 1 + 1 - D.size = 2 by omega]
        exact (gpull_slot hD c).2
      · exact absurd rfl hne)
    P.length P none le_rfl hP.1 hP2
    (by intro z hz; rw [hh] at hz; cases hz; simp [emb])
    (by intro z hz; rw [hl'] at hz; cases hz; simp only [emb]; rw [if_neg (by omega)]; simp)
  obtain ⟨hG, hprop⟩ := proj
  -- the projection is a PC u–v path of G⁺(D°) through the slot
  have hndt : (P.filterMap emb).Nodup := by
    refine hP.1.filterMap (fun a a' v ha ha' => ?_)
    by_cases e1 : 1 ≤ a ∧ a + 1 ≤ D.size
    · simp [emb, e1] at ha
    by_cases e2 : 1 ≤ a' ∧ a' + 1 ≤ D.size
    · simp [emb, e2] at ha'
    simp only [emb, if_neg e1, if_neg e2, Option.mem_def, Option.some.injEq] at ha ha'
    unfold piP at ha ha'; split_ifs at ha ha' <;> omega
  obtain ⟨w, r, hPw⟩ : ∃ w r, P = 0 :: w :: r := by
    cases P with
    | nil => cases hh
    | cons z P' =>
      simp at hh; subst hh
      cases P' with
      | nil => simp at hl'; omega
      | cons w r => exact ⟨w, r, rfl⟩
  have hw1 : w ≠ 1 := fun e => hδ 0 w ⟨[], r, by rw [hPw]; rfl⟩ (Or.inl ⟨rfl, e⟩)
  have hwm : w ≠ D.size := fun e => hm0 0 w ⟨[], r, by rw [hPw]; rfl⟩ (Or.inl ⟨rfl, e⟩)
  have hw : D.size + 2 ≤ w := by
    rw [hPw] at hP
    obtain ⟨c, -, hc, -⟩ := hP.2
    exact phi_zero hD hc hw1 hwm
  have hfm : P.filterMap emb = 0 :: (w + 1 - D.size) :: r.filterMap emb := by
    rw [hPw]
    simp only [List.filterMap_cons, emb]
    rw [if_neg (by omega), if_neg (by omega), hpiP w (by omega)]
    simp [piP]
  have hR := recol (S := Scol k) (f := fcol k) (α := ⟨0, by omega⟩) (β := Fin.last k)
    (z₀ := 0) (A := Gpull D) (A' := plusAdj D)
    (scol_ab (by omega)) (scol_f) (scol_inj)
    (by
      intro c x y hS h
      rw [scol_false] at hS
      unfold Gpull at h
      rw [if_neg (by omega)] at h
      obtain ⟨c', hc', h'⟩ := h
      rw [plusAdj_lt (by simp [fcol]; omega)]
      have e : (⟨(fcol k c).val, by simp [fcol]; omega⟩ : Fin k) = c' :=
        Fin.ext (by simp [fcol]; omega)
      rw [e]; exact h')
    (by
      intro c x y hS h
      rw [scol_true] at hS
      unfold Gpull at h
      rw [if_pos (by omega)] at h
      rw [plusAdj_lt (by simp; omega)]
      simp only
      rw [dpath0 hD]; exact h.1)
    (by
      intro c x y hS h _ _
      rw [scol_true] at hS
      unfold Gpull at h
      rw [if_pos (by omega)] at h
      rw [plusAdj_last (by simp)]
      refine ⟨⟨⟨0, by omega⟩, rfl, ?_⟩, h.2⟩
      rw [dpath0 hD]; exact h.1)
    _ none none hndt hG (Or.inl ⟨rfl, rfl⟩) (fun _ => ⟨rfl, by rw [hfm]; rfl⟩)
  have hpre := hD.2.2.2.2.2.2 (P.filterMap emb) ⟨hndt, (nalt_iff _ _ _).2 hR⟩
    (by rw [hfm]; rfl)
    (by
      refine getLast?_filterMap hl' ?_
      simp only [emb]; rw [if_neg (by omega), hpiP _ (by omega)]
      congr 1; omega)
    (by
      obtain ⟨x, hx, z, hz, hne, hbx, hbz, p, q, hpx, hqz, hpq⟩ := hprop 1 h1P (by simp [emb]; omega)
      simp only [emb] at hpx hqz
      split_ifs at hpx hqz with e1 e2
      cases hpx; cases hqz
      simp only [blk, decide_eq_decide] at hbx hbz
      have hx' : x = D.size ∨ x = D.size + 1 := by omega
      have hz' : z = D.size ∨ z = D.size + 1 := by omega
      rcases hx' with rfl | rfl <;> rcases hz' with rfl | rfl
      · exact absurd rfl hne
      · left
        rwa [hpiP _ le_rfl, hpiP _ (by omega), show D.size + 1 - D.size = 1 by omega,
          show D.size + 1 + 1 - D.size = 2 by omega] at hpq
      · right
        rwa [hpiP _ le_rfl, hpiP _ (by omega), show D.size + 1 - D.size = 1 by omega,
          show D.size + 1 + 1 - D.size = 2 by omega] at hpq
      · exact absurd rfl hne)
  rw [hfm] at hpre
  obtain ⟨t, ht⟩ := hpre
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at ht
  omega

end G3b
end DK
end RhoMinK

open RhoMinK in
theorem solution (k : ℕ) (D : Blk k) (hD : IsDoor D) : G3 (phi D) :=
  DK.phi_G3 hD
