/-
# PC paths for an arbitrary coloured adjacency (not only `KAdj H`)

`GAlt A p l` is `KAlt` with the adjacency `KAdj H` replaced by any `A : Fin k → V → V → Prop` on
any vertex type `V` (`KAlt H = GAlt (KAdj H)`, `kalt_iff`). Used to analyse a system built from
blocks on a vertex type such as `Fin 7 ⊕ (Fin a ⊕ Fin b)` before it is relabelled to `Fin n`.

Contents: transport along maps (`galt_map`, `galt_comap`), sublists (`galt_append_left`,
`galt_append_right`, `galt_infix`), the underlying walk (`galt_chain`), recolouring the first
step (`galt_recolour`), and the projection of a path onto a host system in which every block is
replaced by an edge joining its two corners (`galt_proj`, Lemma C of RM-K R1.6).
-/
import RhoMinK.Defs.Basic
import Mathlib.Data.List.Infix

namespace RhoMinK

variable {k : ℕ} {V W : Type*}

/-- `KAlt` for an arbitrary coloured adjacency `A`. -/
def GAlt (A : Fin k → V → V → Prop) : Option (Fin k) → List V → Prop
  | _, [] => True
  | _, [_] => True
  | p, u :: v :: l => ∃ c : Fin k, p ≠ some c ∧ A c u v ∧ GAlt A (some c) (v :: l)

/-- A PC path of the adjacency `A`. -/
def GPC (A : Fin k → V → V → Prop) (l : List V) : Prop := l.Nodup ∧ GAlt A none l

theorem kalt_iff {n : ℕ} (H : Fin k → Equiv.Perm (Fin n)) :
    ∀ (p : Option (Fin k)) (l : List (Fin n)), KAlt H p l ↔ GAlt (KAdj H) p l
  | _, [] => Iff.rfl
  | _, [_] => Iff.rfl
  | p, u :: v :: l => by
    simp only [KAlt, GAlt]
    exact exists_congr fun c => and_congr Iff.rfl (and_congr Iff.rfl (kalt_iff H _ _))

theorem iskpc_iff {n : ℕ} (H : Fin k → Equiv.Perm (Fin n)) (l : List (Fin n)) :
    IsKPC H l ↔ GPC (KAdj H) l := by
  unfold IsKPC GPC; rw [kalt_iff]

theorem galt_map {A : Fin k → V → V → Prop} {B : Fin k → W → W → Prop} (f : V → W)
    (hf : ∀ c x y, A c x y → B c (f x) (f y)) :
    ∀ (p : Option (Fin k)) (l : List V), GAlt A p l → GAlt B p (l.map f)
  | _, [], _ => trivial
  | _, [_], _ => trivial
  | _, _ :: _ :: _, ⟨c, hp, hc, h⟩ => ⟨c, hp, hf _ _ _ hc, galt_map f hf _ _ h⟩

theorem galt_comap {A : Fin k → V → V → Prop} {B : Fin k → W → W → Prop} (f : W → V)
    (hf : ∀ c x y, A c (f x) (f y) → B c x y) :
    ∀ (p : Option (Fin k)) (l : List W), GAlt A p (l.map f) → GAlt B p l
  | _, [], _ => trivial
  | _, [_], _ => trivial
  | _, _ :: _ :: _, ⟨c, hp, hc, h⟩ => ⟨c, hp, hf _ _ _ hc, galt_comap f hf _ _ h⟩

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

/-- The previous colour only matters through the colour of the first step. -/
theorem galt_recolour {A : Fin k → V → V → Prop} :
    ∀ {q : Option (Fin k)} {l : List V}, GAlt A q l →
      ∃ d : Option (Fin k), ∀ c : Fin k, d ≠ some c → GAlt A (some c) l
  | _, [], _ => ⟨none, fun _ _ => trivial⟩
  | _, [_], _ => ⟨none, fun _ _ => trivial⟩
  | _, _ :: _ :: _, ⟨c', _, hc, h⟩ => ⟨some c', fun _ hne => ⟨c', fun e => hne e.symm, hc, h⟩⟩


/-! ## Projection onto a host (Lemma C of RM-K R1.6, generic form)

`emb : V → Option W` sends a vertex to its host vertex, or to `none` for an interior vertex of a
block; `blk` names the block of a vertex. A maximal run of interior vertices is entered and left
at two different corners of one block; the projection replaces the run by a host edge between
the two corners, which carries every colour, and gives it a colour different from the steps
around it (three colours suffice). -/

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


/-! ## A block attached at two corners is met in few ways (Lemma B of RM-K R1.6, generic form)

`inA` marks the vertices of a block whose only vertices with neighbours outside are its two
corners `κ₁ ≠ κ₂`. A path `P` meets the block in its corners and in corner-free pieces, and a
corner-free piece of a walk lies wholly inside or wholly outside the block. Bounds `L` (pieces
of `P` inside the block with an end at a corner) and `c` (corner to corner) on the block's own
subpaths then bound the number of vertices of `P` in the block, unless `P` lies in the block. -/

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

@[simp] theorem getLast?_cons_snoc (x a : V) (l : List V) : (x :: (l ++ [a])).getLast? = some a := by
  rw [← List.cons_append, List.getLast?_append]; simp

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

/-! ### Bounds of a system, and pulling a block's bounds back -/

/-- Bounds `ρ` (every PC path), `L` (PC paths with an end at `u` or `v`) and `c` (PC paths with
both ends in `{u, v}`) of a system of three Hamiltonian paths with common ends `u`, `v`. -/
def Bnd {m : ℕ} (H : Fin 3 → Equiv.Perm (Fin m)) (u v : Fin m) (c L ρ : ℕ) : Prop :=
  (∀ l, IsKPC H l → l.length ≤ ρ) ∧
  (∀ l, IsKPC H l → (l.head? = some u ∨ l.head? = some v ∨ l.getLast? = some u ∨
    l.getLast? = some v) → l.length ≤ L) ∧
  (∀ l, IsKPC H l → (l.head? = some u ∨ l.head? = some v) →
    (l.getLast? = some u ∨ l.getLast? = some v) → l.length ≤ c)

theorem exists_map {α β : Type*} (f : α → β) :
    ∀ Q : List β, (∀ x ∈ Q, ∃ y, x = f y) → ∃ Q' : List α, Q = Q'.map f
  | [], _ => ⟨[], rfl⟩
  | x :: Q, h => by
    obtain ⟨y, rfl⟩ := h x (by simp)
    obtain ⟨Q', rfl⟩ := exists_map f Q (fun z hz => h z (by simp [hz]))
    exact ⟨y :: Q', rfl⟩

theorem block_bounds {V : Type*} {m : ℕ} {H : Fin 3 → Equiv.Perm (Fin m)} {u v : Fin m} {c L ρ : ℕ}
    (hb : Bnd H u v c L ρ) (A' : Fin 3 → V → V → Prop) (f : Fin m → V)
    (hf : Function.Injective f) (hadj : ∀ c x y, A' c (f x) (f y) → KAdj H c x y)
    {Q : List V} (hQ : GPC A' Q) (hin : ∀ x ∈ Q, ∃ y, x = f y) :
    Q.length ≤ ρ ∧
    (((∃ x ∈ Q.head?, x = f u ∨ x = f v) ∨ (∃ x ∈ Q.getLast?, x = f u ∨ x = f v)) →
      Q.length ≤ L) ∧
    ((∃ x ∈ Q.head?, x = f u ∨ x = f v) → (∃ x ∈ Q.getLast?, x = f u ∨ x = f v) →
      Q.length ≤ c) := by
  obtain ⟨Q', rfl⟩ := exists_map f Q hin
  have hK : IsKPC H Q' := (iskpc_iff H Q').2
    ⟨hQ.1.of_map f, galt_comap f hadj none Q' hQ.2⟩
  have hh : ∀ w, (∃ x ∈ (Q'.map f).head?, x = f w) → Q'.head? = some w := by
    rintro w ⟨x, hx, rfl⟩
    rw [List.head?_map] at hx
    cases h : Q'.head? with
    | none => rw [h] at hx; cases hx
    | some y => rw [h] at hx; simp at hx; rw [hf hx]
  have hl : ∀ w, (∃ x ∈ (Q'.map f).getLast?, x = f w) → Q'.getLast? = some w := by
    rintro w ⟨x, hx, rfl⟩
    rw [List.getLast?_map] at hx
    cases h : Q'.getLast? with
    | none => rw [h] at hx; cases hx
    | some y => rw [h] at hx; simp at hx; rw [hf hx]
  have split : ∀ (o : Option V), (∃ x ∈ o, x = f u ∨ x = f v) →
      (∃ x ∈ o, x = f u) ∨ (∃ x ∈ o, x = f v) := by
    rintro o ⟨x, hx, rfl | rfl⟩
    · exact Or.inl ⟨_, hx, rfl⟩
    · exact Or.inr ⟨_, hx, rfl⟩
  rw [List.length_map]
  refine ⟨hb.1 Q' hK, ?_, ?_⟩
  · rintro (h | h)
    · rcases split _ h with h | h
      · exact hb.2.1 Q' hK (Or.inl (hh u h))
      · exact hb.2.1 Q' hK (Or.inr (Or.inl (hh v h)))
    · rcases split _ h with h | h
      · exact hb.2.1 Q' hK (Or.inr (Or.inr (Or.inl (hl u h))))
      · exact hb.2.1 Q' hK (Or.inr (Or.inr (Or.inr (hl v h))))
  · intro h1 h2
    refine hb.2.2 Q' hK ?_ ?_
    · rcases split _ h1 with h | h
      · exact Or.inl (hh u h)
      · exact Or.inr (hh v h)
    · rcases split _ h2 with h | h
      · exact Or.inl (hl u h)
      · exact Or.inr (hl v h)

/-- A block `f(Fin m)` of a system on `V` (adjacency `A'`), attached at its corners `f u`, `f v`:
the bound of the whole path when it lies in the block, and the outcome of Lemma B. -/
theorem block_out {m : ℕ} {H : Fin 3 → Equiv.Perm (Fin m)} {u v : Fin m} {c L ρ : ℕ}
    (hb : Bnd H u v c L ρ) (A' : Fin 3 → V → V → Prop) (f : Fin m → V)
    (hf : Function.Injective f) (hadj : ∀ c x y, A' c (f x) (f y) → KAdj H c x y)
    (isX : V → Bool) (hX : ∀ x, isX x = true → ∃ y, x = f y) (hfX : ∀ y, isX (f y) = true)
    (hout : ∀ x y, (∃ c, A' c x y) → isX x = true → isX y = false → x = f u ∨ x = f v)
    (hsymm : ∀ c x y, A' c x y → A' c y x) (huv : u ≠ v) (hc2 : 2 ≤ c)
    {P : List V} (hP : GPC A' P) :
    ((∀ x ∈ P, isX x = true) → P.length ≤ ρ) ∧ BOut isX (f u) (f v) c L P := by
  refine ⟨fun h => (block_bounds hb A' f hf hadj hP (fun x hx => hX x (h x hx))).1, ?_⟩
  refine block_count hout (fun x y ⟨c, h⟩ hx hy => hout y x ⟨c, hsymm _ _ _ h⟩ hy hx) hc2 hP.1
    (galt_chain _ _ hP.2) (fun e => huv (hf e)) (hfX u) (hfX v) ?_ ?_
  · intro s Q t hst hQ hcorner
    have hinf : Q <:+: P := ⟨s, t, hst⟩
    exact (block_bounds hb A' f hf hadj (gpc_infix hP hinf) (fun x hx => hX x (hQ x hx))).2.1
      hcorner
  · intro s Q t hst hQ h1 h2
    have hinf : Q <:+: P := ⟨s, t, hst⟩
    exact (block_bounds hb A' f hf hadj (gpc_infix hP hinf) (fun x hx => hX x (hQ x hx))).2.2
      h1 h2

end RhoMinK
