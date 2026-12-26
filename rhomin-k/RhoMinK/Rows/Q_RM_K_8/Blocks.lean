/-
# Q-RM-K.8 — blocks: basic facts, substitution D[B], series B₁·B₂ (their paths and edges)
-/
import RhoMinK.Support.NPath

namespace RhoMinK
namespace DK

variable {k : ℕ}

/-! ### Lists of naturals -/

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

/-! ### Blocks -/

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

/-! ### Bounds: monotonicity and trivial bounds -/

theorem cple_mono {B : Blk k} {a b : ℕ} (h : CPLe B a) (hab : a ≤ b) : CPLe B b :=
  fun l h1 h2 h3 h4 => (h l h1 h2 h3 h4).trans hab
theorem cle_mono {B : Blk k} {a b : ℕ} (h : CLe B a) (hab : a ≤ b) : CLe B b :=
  fun l h1 h2 h3 => (h l h1 h2 h3).trans hab
theorem lle_mono {B : Blk k} {a b : ℕ} (h : LLe B a) (hab : a ≤ b) : LLe B b :=
  fun l h1 h2 => (h l h1 h2).trans hab
theorem rhole_mono {B : Blk k} {a b : ℕ} (h : RhoLe B a) (hab : a ≤ b) : RhoLe B b :=
  fun l h1 => (h l h1).trans hab

theorem cle_of_lle {B : Blk k} {a : ℕ} (h : LLe B a) : CLe B a :=
  fun l h1 h2 _ => h l h1 (Or.inl h2)

theorem size_bounds {B : Blk k} (hB : IsBlock B) :
    CPLe B B.size ∧ CLe B B.size ∧ LLe B B.size ∧ RhoLe B B.size :=
  ⟨fun _ h1 ⟨_, _, h2⟩ _ _ => len_le_size hB h1 h2, fun _ h _ _ => len_le_size hB h.1 h.2,
    fun _ h _ => len_le_size hB h.1 h.2, fun _ h => len_le_size hB h.1 h.2⟩


/-! ### Door gadgets: the slot splits every path -/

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

/-! ### A path of D with the slot replaced by a list `X` (substitution and Φ) -/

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


/-! ### Substitution D[B] -/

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


/-! ### Series B₁·B₂ -/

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
