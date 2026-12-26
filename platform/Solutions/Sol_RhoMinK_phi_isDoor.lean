import Definitions.Def_RhoMinK_Door
import Definitions.Def_RhoMinK_Block
import Theorems.Thm_RhoMinK_G3_phi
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

theorem phi_isBlock {D : Blk k} (hD : IsDoor D) : IsBlock (phi D) := by
  have h4 := hD.2.1
  have hsz : (phi D).size = D.size + (D.size - 1) := by rw [phi_size]; omega
  have key : ∀ c : Fin (k + 1), ((phi D).path c).Nodup ∧
      (∀ x, x ∈ (phi D).path c ↔ x < (phi D).size) ∧ ((phi D).path c).head? = some 0 ∧
      ((phi D).path c).getLast? = some ((phi D).size - 1) := by
    intro c
    cases c using Fin.cases with
    | zero =>
      rw [phi_path0, phi_size]
      refine ⟨List.nodup_range, fun x => List.mem_range, ?_, ?_⟩
      · rw [List.head?_range]; simp; omega
      · rw [List.getLast?_range]; simp; omega
    | succ c =>
      obtain ⟨pre, post, hpp, hh, hl, h1, h2⟩ := door_split hD c
      rw [phi_path_succ (by omega) hpp h1 h2, hsz]
      exact split_block hD hpp hh hl h1 h2 (phi_X hD c).1 (phi_X hD c).2
  exact isBlock_of (by rw [hsz]; omega) (fun c => (key c).1) (fun c => (key c).2.1)
    (fun c => (key c).2.2.1) (fun c => (key c).2.2.2)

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

section Door
variable {D : Blk k} (hD : IsDoor D)
include hD
theorem phi_G1 (c : Fin (k + 1)) : [1, 2] <:+: (phi D).path c := by
  have h4 := hD.2.1
  cases c using Fin.cases with
  | zero => rw [phi_path0]; exact range_pair (by omega)
  | succ c =>
    obtain ⟨pre, post, hpp, -, -, h1, h2⟩ := door_split hD c
    rw [phi_path_succ (by omega) hpp h1 h2]
    have h12 : [1, 2] <:+: (D.path c).map (iota D.size) := by
      have := (hD.2.2.2.2.1 c).map (iota D.size)
      simpa [iota] using this
    exact (h12.trans (List.prefix_append _ _).isInfix).trans (List.infix_append _ _ _)

theorem phi_G2 (c : Fin (k + 1)) (hc : c.val ≠ 0) : ¬ ladj ((phi D).path c) 0 1 := by
  have h4 := hD.2.1
  cases c using Fin.cases with
  | zero => exact absurd rfl hc
  | succ c =>
    intro h
    rcases phi_edge hD h with ⟨a, b, -, ha, hb, hx, hy⟩ | hv | ⟨a, b, -, a1, a2, b1, b2, -, -, hx, hy⟩ |
        ⟨a, -, a1, a2, -, hxy⟩ | ⟨a, -, -, a1, a2, -, hxy⟩
    · unfold iota at hx; split_ifs at hx <;> omega
    · omega
    · unfold ren at hy; split_ifs at hy <;> omega
    · unfold ren at hxy; split_ifs at hxy <;> omega
    · rcases hxy with ⟨h1, -⟩ | ⟨-, h2⟩ <;> omega

end Door
section G3b
variable {D : Blk k} (hD : IsDoor D)
include hD
/-- **Proposition PHI**, (G3). -/
theorem phi_G3 : G3 (phi D) :=
  RhoMinK.G3_phi k D hD

end G3b
end DK
end RhoMinK

-- from RhoMinK.Rows.Q_RM_K_8.Dk
namespace RhoMinK
namespace DK
variable {k : ℕ}
/-- **Proposition PHI**: Φ maps door gadgets with `k` colours to door gadgets with `k + 1`
colours, and |Φ(D)| = 2|D| − 1. -/
theorem phi_door {D : Blk k} (hD : IsDoor D) : IsDoor (phi D) ∧ (phi D).size = 2 * D.size - 1 := by
  refine ⟨⟨by have := hD.1; omega, by rw [phi_size]; have := hD.2.1; omega, phi_isBlock hD, ?_,
    phi_G1 hD, phi_G2 hD, phi_G3 hD⟩, rfl⟩
  intro c hc
  have : c = 0 := Fin.ext hc
  subst this; rfl

end DK
end RhoMinK

open RhoMinK in
theorem solution (k : ℕ) (D : Blk k) (hD : IsDoor D) :
    IsDoor (phi D) ∧ (phi D).size = 2 * D.size - 1 :=
  DK.phi_door hD
