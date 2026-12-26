import Definitions.Def_RhoMinK_Door
import Definitions.Def_RhoMinK_Block
import Theorems.Thm_RhoMinK_doorK_isDoor
import Theorems.Thm_RhoMinK_series_bounds
import Theorems.Thm_RhoMinK_subst_door_bounds
import Theorems.Thm_RhoMinK_subst_nest_bounds
import Mathlib.Algebra.Group.Nat.Defs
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
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

-- from RhoMinK.Support.GPath
namespace RhoMinK
variable {k : ℕ} {V W : Type*}
/-- `KAlt` for an arbitrary coloured adjacency `A`. -/
def GAlt (A : Fin k → V → V → Prop) : Option (Fin k) → List V → Prop
  | _, [] => True
  | _, [_] => True
  | p, u :: v :: l => ∃ c : Fin k, p ≠ some c ∧ A c u v ∧ GAlt A (some c) (v :: l)

theorem galt_chain {A : Fin k → V → V → Prop} :
    ∀ (p : Option (Fin k)) (l : List V), GAlt A p l → l.IsChain (fun u v => ∃ c, A c u v)
  | _, [], _ => List.IsChain.nil
  | _, [_], _ => List.IsChain.singleton _
  | _, _ :: _ :: _, ⟨c, _, hc, h⟩ => List.isChain_cons_cons.2 ⟨⟨c, hc⟩, galt_chain _ _ h⟩

section Block
variable (Adj : V → V → Prop) (inA : V → Bool) (κ₁ κ₂ : V)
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

section Pairs
variable {α : Type*}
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

/-- Every PC path of a block has at most `size` vertices. -/
theorem len_le_size {B : Blk k} (hB : IsBlock B) {p : Option (Fin k)} {l : List ℕ} (hnd : l.Nodup)
    (h : NAlt (blkAdj B) p l) : l.length ≤ B.size := by
  by_cases h2 : 2 ≤ l.length
  · exact len_le_of_lt hnd (elems_lt hB h h2)
  · have := hB.1; omega

theorem isBlock_of {B : Blk k} (h2 : 2 ≤ B.size) (hnd : ∀ c, (B.path c).Nodup)
    (hmem : ∀ c x, x ∈ B.path c ↔ x < B.size) (hh : ∀ c, (B.path c).head? = some 0)
    (hl : ∀ c, (B.path c).getLast? = some (B.size - 1)) : IsBlock B :=
  ⟨h2, fun c => ⟨(List.perm_ext_iff_of_nodup (hnd c) List.nodup_range).2 (fun x => by
    rw [hmem, List.mem_range]), hh c, hl c⟩⟩

theorem cple_mono {B : Blk k} {a b : ℕ} (h : CPLe B a) (hab : a ≤ b) : CPLe B b :=
  fun l h1 h2 h3 h4 => (h l h1 h2 h3 h4).trans hab

theorem cle_mono {B : Blk k} {a b : ℕ} (h : CLe B a) (hab : a ≤ b) : CLe B b :=
  fun l h1 h2 h3 => (h l h1 h2 h3).trans hab

theorem lle_mono {B : Blk k} {a b : ℕ} (h : LLe B a) (hab : a ≤ b) : LLe B b :=
  fun l h1 h2 => (h l h1 h2).trans hab

theorem rhole_mono {B : Blk k} {a b : ℕ} (h : RhoLe B a) (hab : a ≤ b) : RhoLe B b :=
  fun l h1 => (h l h1).trans hab

theorem size_bounds {B : Blk k} (hB : IsBlock B) :
    CPLe B B.size ∧ CLe B B.size ∧ LLe B B.size ∧ RhoLe B B.size :=
  ⟨fun _ h1 ⟨_, _, h2⟩ _ _ => len_le_size hB h1 h2, fun _ h _ _ => len_le_size hB h.1 h.2,
    fun _ h _ => len_le_size hB h.1 h.2, fun _ h => len_le_size hB h.1 h.2⟩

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

theorem series_isBlock {B₁ B₂ : Blk k} (h₁ : IsBlock B₁) (h₂ : IsBlock B₂) :
    IsBlock (series B₁ B₂) :=
  (RhoMinK.series_bounds k B₁ B₂ h₁ h₂).1

end DK
end RhoMinK

-- from RhoMinK.Rows.Q_RM_K_8.Bounds
namespace RhoMinK
namespace DK
variable {k : ℕ}
section Ser
variable {B₁ B₂ : Blk k} (h₁ : IsBlock B₁) (h₂ : IsBlock B₂)
include h₁ h₂
/-- **Lemma SER**, c′. -/
theorem ser_cp {a b : ℕ} (ha : CPLe B₁ a) (hb : CLe B₂ b) : CPLe (series B₁ B₂) (a + b - 1) :=
  (RhoMinK.series_bounds k B₁ B₂ h₁ h₂).2.1 a b ha hb

/-- **Lemma SER**, L. -/
theorem ser_L {c₁ c₂ L₁ L₂ : ℕ} (hc₁ : CLe B₁ c₁) (hc₂ : CLe B₂ c₂) (hL₁ : LLe B₁ L₁)
    (hL₂ : LLe B₂ L₂) :
    LLe (series B₁ B₂) (max (max L₁ L₂) (max (c₁ + L₂ - 1) (c₂ + L₁ - 1))) :=
  (RhoMinK.series_bounds k B₁ B₂ h₁ h₂).2.2.1 c₁ c₂ L₁ L₂ hc₁ hc₂ hL₁ hL₂

/-- **Lemma SER**, ρ. -/
theorem ser_rho {ρ₁ ρ₂ L₁ L₂ : ℕ} (hr₁ : RhoLe B₁ ρ₁) (hr₂ : RhoLe B₂ ρ₂) (hL₁ : LLe B₁ L₁)
    (hL₂ : LLe B₂ L₂) : RhoLe (series B₁ B₂) (max (max ρ₁ ρ₂) (L₁ + L₂ - 1)) :=
  (RhoMinK.series_bounds k B₁ B₂ h₁ h₂).2.2.2 ρ₁ ρ₂ L₁ L₂ hr₁ hr₂ hL₁ hL₂

end Ser
section Sub
variable {D B : Blk k} (hD : IsDoor D) (hB : IsBlock B)
include hD hB
/-- **Lemma DOOR_k** (a): c′(D[B]) ≤ |D|. -/
theorem door_cp (hk : 3 ≤ k) : CPLe (subst D B) D.size :=
  (RhoMinK.subst_door_bounds k hk D B hD hB).2.1

/-- **Lemma DOOR_k** (b): c(D[B]) ≤ max(|D|, |D| − 2 + c′(B)). -/
theorem door_c (hk : 3 ≤ k) {c' : ℕ} (hc' : CPLe B c') :
    CLe (subst D B) (max D.size (D.size - 2 + c')) :=
  (RhoMinK.subst_door_bounds k hk D B hD hB).2.2 c' hc'

/-- **Lemma NEST_k**, L: L(D[B]) ≤ L(B) + |D| − 1. -/
theorem nest_L {L : ℕ} (hL : LLe B L) (hL2 : 2 ≤ L) : LLe (subst D B) (L + D.size - 1) :=
  (RhoMinK.subst_nest_bounds k D B hD hB L hL hL2).1

/-- **Lemma NEST_k**, ρ: ρ(D[B]) ≤ max(ρ(B), 2L(B) + |D| − 2). -/
theorem nest_rho {L ρ : ℕ} (hL : LLe B L) (hL2 : 2 ≤ L) (hρ : RhoLe B ρ) :
    RhoLe (subst D B) (max ρ (2 * L + D.size - 2)) :=
  (RhoMinK.subst_nest_bounds k D B hD hB L hL hL2).2 ρ hρ

end Sub
end DK
end RhoMinK

-- from RhoMinK.Rows.Q_RM_K_8.Dk
namespace RhoMinK
namespace DK
variable {k : ℕ}
/-- **The gadgets D_k**: for every `k ≥ 2`, D_k is a door gadget on `2^k + 1` vertices. -/
theorem doorK_door : ∀ k : ℕ, 2 ≤ k → IsDoor (doorK k) ∧ (doorK k).size = 2 ^ k + 1 :=
  fun k hk => RhoMinK.doorK_isDoor k hk

end DK
end RhoMinK

-- from RhoMinK.Rows.Q_RM_K_8.Tk
namespace RhoMinK
namespace DK
variable {k : ℕ}
/-- The bounds of Proposition T_k at height `h` for a gadget of size `g`. -/
def TInv (B : Blk k) (g h : ℕ) : Prop :=
  IsBlock B ∧ CPLe B g ∧ CLe B (4 * g - 5) ∧ LLe B ((6 * g - 8) * h + 2) ∧
    RhoLe B (max 2 ((12 * g - 16) * h + 4 - g))

theorem tinv_mono {B : Blk k} {g h₁ h₂ : ℕ} (h : TInv B g h₁) (hle : h₁ ≤ h₂) : TInv B g h₂ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have m1 := Nat.mul_le_mul_left (6 * g - 8) hle
  have m2 := Nat.mul_le_mul_left (12 * g - 16) hle
  exact ⟨h1, h2, h3, lle_mono h4 (by omega), rhole_mono h5 (by omega)⟩

theorem E_isBlock : IsBlock (E k) :=
  isBlock_of (by simp [E]) (fun _ => by simp [E]) (fun _ x => by simp [E]; omega)
    (fun _ => rfl) (fun _ => rfl)

theorem tinv_E {g : ℕ} (hg : 2 ≤ g) : TInv (E k) g 0 := by
  obtain ⟨b1, b2, b3, b4⟩ := size_bounds (E_isBlock (k := k))
  have : (E k).size = 2 := rfl
  rw [this] at b1 b2 b3 b4
  exact ⟨E_isBlock, cple_mono b1 hg, cle_mono b2 (by omega), lle_mono b3 (by simp),
    rhole_mono b4 (by omega)⟩

theorem tinv_node (hk : 3 ≤ k) {D B₁ B₂ : Blk k} (hD : IsDoor D) {g H : ℕ} (hg : D.size = g)
    (h₁ : TInv B₁ g H) (h₂ : TInv B₂ g H) : TInv (nodeN D B₁ B₂) g (H + 1) := by
  have g4 := hD.2.1
  rw [hg] at g4
  obtain ⟨b1, cp1, c1, L1, r1⟩ := h₁
  obtain ⟨b2, cp2, c2, L2, r2⟩ := h₂
  set X := (6 * g - 8) * H with hX
  have e1 : (12 * g - 16) * H = 2 * X := by rw [hX, ← mul_assoc]; congr 1; omega
  have e2 : (6 * g - 8) * (H + 1) = X + (6 * g - 8) := by rw [hX]; ring
  have e3 : (12 * g - 16) * (H + 1) = 2 * X + (12 * g - 16) := by rw [mul_add, e1]; ring
  rw [e1] at r1 r2
  -- T = D[B₂]
  have bT := subst_isBlock hD b2
  have cT := cle_mono (door_c hD b2 hk cp2) (show max D.size (D.size - 2 + g) ≤ 2 * g - 2 by omega)
  have LT := nest_L hD b2 L2 (by omega)
  have rT := nest_rho hD b2 L2 (by omega) r2
  -- S = B₁ · T
  have bS := series_isBlock b1 bT
  have cpS := cple_mono (ser_cp b1 bT cp1 cT) (show g + (2 * g - 2) - 1 ≤ 3 * g - 3 by omega)
  have LS := lle_mono (ser_L b1 bT c1 cT L1 LT) (show max (max (X + 2) (X + 2 + D.size - 1))
    (max (4 * g - 5 + (X + 2 + D.size - 1) - 1) (2 * g - 2 + (X + 2) - 1)) ≤ X + 5 * g - 5 by omega)
  have rS := rhole_mono (ser_rho b1 bT r1 rT L1 LT) (show max (max (max 2 (2 * X + 4 - g))
    (max (max 2 (2 * X + 4 - g)) (2 * (X + 2) + D.size - 2))) (X + 2 + (X + 2 + D.size - 1) - 1)
    ≤ max 2 (2 * X + 4 - g) ⊔ (2 * X + g + 2) by omega)
  -- B = D[S]
  refine ⟨subst_isBlock hD bS, hg ▸ door_cp hD bS hk, ?_, ?_, ?_⟩
  · exact cle_mono (door_c hD bS hk cpS) (by omega)
  · rw [e2]; exact lle_mono (nest_L hD bS LS (by omega)) (by omega)
  · rw [e3]; exact rhole_mono (nest_rho hD bS LS (by omega) rS) (by omega)

/-- **Proposition T_k** (from a door gadget `doorK k` of size `2^k + 1`). -/
theorem tk (hk : 3 ≤ k) (hD : IsDoor (doorK k)) (hsz : (doorK k).size = 2 ^ k + 1) :
    ∀ (B : Blk k) (h : ℕ), InT k B h → TInv B (2 ^ k + 1) h := by
  intro B h hB
  induction hB with
  | leaf => exact tinv_E (by have := Nat.one_le_two_pow (n := k); omega)
  | node _ _ ih₁ ih₂ =>
    exact tinv_node hk hD hsz (tinv_mono ih₁ (le_max_left _ _)) (tinv_mono ih₂ (le_max_right _ _))

end DK
end RhoMinK

open RhoMinK in
theorem solution (k : ℕ) (hk : 3 ≤ k) (B : Blk k) (h : ℕ) (hB : InT k B h) :
    IsBlock B ∧
    CPLe B (2 ^ k + 1) ∧
    CLe B (4 * (2 ^ k + 1) - 5) ∧
    LLe B ((6 * (2 ^ k + 1) - 8) * h + 2) ∧
    RhoLe B (max 2 ((12 * (2 ^ k + 1) - 16) * h + 4 - (2 ^ k + 1))) := by
  have hD := DK.doorK_door k (by omega)
  exact DK.tk hk hD.1 hD.2 B h hB
