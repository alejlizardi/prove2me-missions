/-
# The two lines of G^t, oriented towards t

G^t is two paths sharing the vertex t = (t, true) (REACH §2: 𝒫 and 𝒱) plus rungs. `rpar x` is the
neighbour of `x` one step closer to t along its own line ("parent"); `dst x` is the distance to t along
that line. Facts: the parent is adjacent (`par_adj`), closer (`par_dst`), on the same line or equal to t
(`par_flag_*`), the parent map is injective away from t (`par_inj`), and t has at most two children
on each line (`card_tchildren_*`).
-/
import RhoMinLean.Split

namespace RhoMin

variable {n : ℕ} (σ : Equiv.Perm (Fin n)) (t : Fin n)

/-- One step towards t along the P-line (positions). -/
def pstep (v : Fin n) : Fin n :=
  if h : v.val < t.val then ⟨v.val + 1, by have := t.isLt; omega⟩
  else ⟨v.val - 1, by have := v.isLt; omega⟩

/-- One step towards t along the V-line (values). -/
def vstep (v : Fin n) : Fin n :=
  σ.symm (if h : (σ v).val < (σ t).val then ⟨(σ v).val + 1, by have := (σ t).isLt; omega⟩
    else ⟨(σ v).val - 1, by have := (σ v).isLt; omega⟩)

/-- The parent of a copy: one step towards t on its line (t itself is the copy `(t, true)`). -/
def rpar (x : Fin n × Bool) : Fin n × Bool :=
  if x.2 then (vstep σ t x.1, true)
  else if pstep t x.1 = t then (t, true) else (pstep t x.1, false)

/-- Distance to t along the line of the copy. -/
def dst (x : Fin n × Bool) : ℕ :=
  if x.2 then ((σ x.1).val - (σ t).val) + ((σ t).val - (σ x.1).val)
  else (x.1.val - t.val) + (t.val - x.1.val)

theorem pstep_val (v : Fin n) :
    (pstep t v).val = if v.val < t.val then v.val + 1 else v.val - 1 := by
  unfold pstep; split_ifs <;> rfl

theorem vstep_val (v : Fin n) :
    (σ (vstep σ t v)).val = if (σ v).val < (σ t).val then (σ v).val + 1 else (σ v).val - 1 := by
  unfold vstep; rw [Equiv.apply_symm_apply]; split_ifs <;> rfl

variable {t}

theorem ok_rpar (ht0 : t.val ≠ 0) (x : Fin n × Bool) (hx : Ok t x) : Ok t (rpar σ t x) := by
  rcases x with ⟨v, b⟩
  cases b
  · simp only [rpar, Bool.false_eq_true, ↓reduceIte]
    split_ifs with h
    · exact Or.inl rfl
    · rcases hx with hb | ⟨h0, hvt⟩
      · simp at hb
      refine Or.inr ⟨?_, h⟩
      have hv : v.val ≠ t.val := fun e => hvt (Fin.ext e)
      rw [pstep_val]; split_ifs <;> omega
  · exact Or.inl rfl

/-- The parent, on the vertex type of G^t. -/
def par (ht0 : t.val ≠ 0) (x : SV t) : SV t := ⟨rpar σ t x.1, ok_rpar σ ht0 x.1 x.2⟩

/-- The vertex t of G^t. -/
def tv (t : Fin n) : SV t := ⟨(t, true), Or.inl rfl⟩

theorem ne_tv_iff {x : SV t} : x ≠ tv t ↔ x.1 ≠ (t, true) := by
  constructor
  · intro h e; exact h (Subtype.ext e)
  · intro h e; exact h (by rw [e]; rfl)

/-- A copy other than t is not at position t. -/
theorem pos_ne_of_ne_tv {x : SV t} (h : x ≠ tv t) : x.1.1 ≠ t := by
  rcases x with ⟨⟨v, b⟩, hok⟩
  intro hv; simp only at hv; subst hv
  rcases hok with hb | ⟨_, hne⟩
  · simp only at hb; subst hb; exact h rfl
  · exact hne rfl

theorem par_adj (ht0 : t.val ≠ 0) (x : SV t) (hx : x ≠ tv t) : (Gt σ t).Adj x (par σ ht0 x) := by
  have hxt := pos_ne_of_ne_tv hx
  rcases x with ⟨⟨v, b⟩, hok⟩
  simp only at hxt
  have hv : v.val ≠ t.val := fun e => hxt (Fin.ext e)
  change GAdj σ t (v, b) (rpar σ t (v, b))
  cases b
  · simp only [rpar, Bool.false_eq_true, ↓reduceIte]
    have hp : PAdj v (pstep t v) := by
      unfold PAdj; rw [pstep_val]; split_ifs <;> omega
    split_ifs with h
    · exact Or.inr (Or.inr ⟨h ▸ hp, Or.inl rfl, Or.inr rfl⟩)
    · exact Or.inr (Or.inr ⟨hp, Or.inl rfl, Or.inl rfl⟩)
  · simp only [rpar, ↓reduceIte]
    have hσ : (σ v).val ≠ (σ t).val := fun e => hxt (σ.injective (Fin.ext e))
    refine Or.inr (Or.inl ⟨rfl, rfl, ?_⟩)
    show (σ v).val + 1 = (σ (vstep σ t v)).val ∨ (σ (vstep σ t v)).val + 1 = (σ v).val
    rw [vstep_val]; split_ifs <;> omega

theorem par_dst (ht0 : t.val ≠ 0) (x : SV t) (hx : x ≠ tv t) :
    dst σ t (par σ ht0 x).1 < dst σ t x.1 := by
  have hxt := pos_ne_of_ne_tv hx
  rcases x with ⟨⟨v, b⟩, hok⟩
  simp only at hxt
  have hv : v.val ≠ t.val := fun e => hxt (Fin.ext e)
  simp only [par]
  cases b
  · simp only [rpar, Bool.false_eq_true, ↓reduceIte]
    split_ifs with h
    · simp only [dst, ↓reduceIte, Bool.false_eq_true]; omega
    · simp only [dst, Bool.false_eq_true, ↓reduceIte]; rw [pstep_val]; split_ifs <;> omega
  · have hσ : (σ v).val ≠ (σ t).val := fun e => hxt (σ.injective (Fin.ext e))
    simp only [rpar, dst, ↓reduceIte]; rw [vstep_val]; split_ifs <;> omega

theorem par_flag_true (ht0 : t.val ≠ 0) (x : SV t) (h : x.1.2 = true) :
    (par σ ht0 x).1.2 = true := by
  simp [par, rpar, h]

theorem par_flag_false (ht0 : t.val ≠ 0) (x : SV t) (h : x.1.2 = false) :
    (par σ ht0 x).1.2 = false ∨ par σ ht0 x = tv t := by
  simp only [par, rpar, h, Bool.false_eq_true, ↓reduceIte]
  split_ifs
  · right; rfl
  · left; rfl

theorem par_inj (ht0 : t.val ≠ 0) (x y : SV t) (hx : x ≠ tv t) (hy : y ≠ tv t)
    (hxy : par σ ht0 x = par σ ht0 y) (hp : par σ ht0 x ≠ tv t) : x = y := by
  have hxt := pos_ne_of_ne_tv hx
  have hyt := pos_ne_of_ne_tv hy
  rw [ne_tv_iff] at hp
  have hxy' : rpar σ t x.1 = rpar σ t y.1 := congrArg Subtype.val hxy
  simp only [par] at hp
  rcases x with ⟨⟨v, b⟩, hokx⟩
  rcases y with ⟨⟨w, c⟩, hoky⟩
  simp only at hxt hyt hxy' hp
  have hv : v.val ≠ t.val := fun e => hxt (Fin.ext e)
  have hw : w.val ≠ t.val := fun e => hyt (Fin.ext e)
  apply Subtype.ext
  cases b <;> cases c <;> simp only [rpar, Bool.false_eq_true, ↓reduceIte] at hxy' hp
  · -- both P-copies
    split_ifs at hxy' hp with h1 h2 h2
    · exact absurd rfl hp
    · simp at hxy'
    · simp at hxy'
    · have e := congrArg (fun p : Fin n × Bool => p.1.val) hxy'
      simp only [pstep_val] at e
      have h1' : (pstep t v).val ≠ t.val := fun e' => h1 (Fin.ext e')
      rw [pstep_val] at h1'
      have hvw : v = w := Fin.ext (by split_ifs at e h1' <;> omega)
      subst hvw; rfl
  · split_ifs at hxy' hp with h
    · exact absurd rfl hp
    · simp at hxy'
  · split_ifs at hxy' with h
    · exact absurd (by simp_all) hp
    · simp at hxy'
  · -- both V-copies
    have e := congrArg (fun p : Fin n × Bool => (σ p.1).val) hxy'
    simp only [vstep_val] at e
    have hp' : (σ (vstep σ t v)).val ≠ (σ t).val := by
      intro e'; apply hp; rw [σ.injective (Fin.ext e')]
    rw [vstep_val] at hp'
    have hσv : (σ v).val ≠ (σ t).val := fun e => hxt (σ.injective (Fin.ext e))
    have hσw : (σ w).val ≠ (σ t).val := fun e => hyt (σ.injective (Fin.ext e))
    have hvw : v = w := σ.injective (Fin.ext (by split_ifs at e hp' <;> omega))
    subst hvw; rfl

/-- t has at most two children on each line. -/
theorem card_tchildren (ht0 : t.val ≠ 0) (s : Finset (SV t)) (b : Bool) :
    (s.filter (fun x => x.1.2 = b ∧ par σ ht0 x = tv t ∧ x ≠ tv t)).card ≤ 2 := by
  classical
  let f : SV t → ℕ := fun x => if b then (σ x.1.1).val else x.1.1.val
  let m : ℕ := if b then (σ t).val else t.val
  have hmaps : Set.MapsTo f ↑(s.filter (fun x => x.1.2 = b ∧ par σ ht0 x = tv t ∧ x ≠ tv t))
      ↑({m + 1, m - 1} : Finset ℕ) := by
    intro x hx
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx
    obtain ⟨_, hb, hpar, hne⟩ := hx
    have hxt := pos_ne_of_ne_tv hne
    have e : rpar σ t x.1 = (t, true) := congrArg Subtype.val hpar
    rcases x with ⟨⟨v, c⟩, hok⟩
    simp only at hb hxt e; subst hb
    have hv : v.val ≠ t.val := fun e => hxt (Fin.ext e)
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff,
      f, m]
    cases c
    · simp only [rpar, Bool.false_eq_true, ↓reduceIte] at e ⊢
      split_ifs at e with h
      · have := congrArg Fin.val h; rw [pstep_val] at this; split_ifs at this <;> omega
      · simp at e
    · simp only [rpar, ↓reduceIte, Prod.mk.injEq, and_true] at e ⊢
      have := congrArg (fun z => (σ z).val) e; simp only [vstep_val] at this
      split_ifs at this <;> omega
  have hinj : Set.InjOn f ↑(s.filter (fun x => x.1.2 = b ∧ par σ ht0 x = tv t ∧ x ≠ tv t)) := by
    intro x hx y hy hxy
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx hy
    apply Subtype.ext
    rcases x with ⟨⟨v, c⟩, _⟩
    rcases y with ⟨⟨w, d⟩, _⟩
    simp only at hx hy
    obtain ⟨_, hc, -⟩ := hx
    obtain ⟨_, hd, -⟩ := hy
    show (v, c) = (w, d)
    rw [hc, hd]
    cases b
    · simp only [f, Bool.false_eq_true, ↓reduceIte] at hxy; rw [Fin.ext hxy]
    · simp only [f, ↓reduceIte] at hxy; rw [σ.injective (Fin.ext hxy)]
  exact (Finset.card_le_card_of_injOn f hmaps hinj).trans Finset.card_le_two

end RhoMin
