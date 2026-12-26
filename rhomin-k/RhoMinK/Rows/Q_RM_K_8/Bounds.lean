/-
# Q-RM-K.8 — the bounds: Lemma SER (series), Lemma DOOR_k and Lemma NEST_k (substitution)
-/
import RhoMinK.Rows.Q_RM_K_8.Blocks

namespace RhoMinK
namespace DK

variable {k : ℕ}

theorem one_le_of_lle {B : Blk k} {L : ℕ} (h : LLe B L) : 1 ≤ L :=
  h [0] ⟨List.nodup_singleton 0, trivial⟩ (Or.inl rfl)

theorem one_le_of_rhole {B : Blk k} {ρ : ℕ} (h : RhoLe B ρ) : 1 ≤ ρ :=
  h [0] ⟨List.nodup_singleton 0, trivial⟩

theorem head_mem {l : List ℕ} {x : ℕ} (h : l.head? = some x) : x ∈ l := List.mem_of_mem_head? h
theorem last_mem {l : List ℕ} {x : ℕ} (h : l.getLast? = some x) : x ∈ l := List.mem_of_getLast? h

/-! ### Lemma SER -/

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

/-! ### Lemmas DOOR_k and NEST_k -/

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

theorem gpc_inner {Q : List ℕ} (hQ : ∀ x ∈ Q, 1 ≤ x ∧ x ≤ B.size)
    (h : GPC (blkAdj (subst D B)) Q) : GPC (blkAdj B) (Q.map (· - 1)) :=
  ⟨h.1.map_on (fun a ha b hb e => by have := hQ a ha; have := hQ b hb; omega),
    sub_inner hD hB hQ h.2⟩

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

omit hD hB in
theorem len_le_countP_add (p : ℕ → Bool) (l : List ℕ) {m : ℕ}
    (h : (l.filter (fun x => !p x)).length ≤ m) : l.length ≤ l.countP p + m := by
  have h1 := List.length_eq_countP_add_countP p (l := l)
  have h2 : l.countP (fun a => ¬p a) = (l.filter (fun x => !p x)).length := by
    rw [List.countP_eq_length_filter]; congr 1; apply List.filter_congr; intro x _; simp
  omega

/-- Lemma B (Support/GPath) for the inner block `{1, …, |B|}` of D[B], corners `1`, `|B|`. -/
theorem nest_out {L : ℕ} (hL : LLe B L) (hL2 : 2 ≤ L) {P : List ℕ}
    (hP : GPC (blkAdj (subst D B)) P) :
    BOut (fun x => decide (1 ≤ x ∧ x ≤ B.size)) 1 B.size L L P := by
  have hb := hB.1
  have key : ∀ Q : List ℕ, Q <:+: P → (∀ x ∈ Q, decide (1 ≤ x ∧ x ≤ B.size) = true) →
      ((∃ x ∈ Q.head?, x = 1 ∨ x = B.size) ∨ (∃ x ∈ Q.getLast?, x = 1 ∨ x = B.size)) →
      Q.length ≤ L := by
    intro Q hinf hQ hcorner
    have hQ' : GPC (blkAdj (subst D B)) Q := gpc_infix hP hinf
    have hin : ∀ x ∈ Q, 1 ≤ x ∧ x ≤ B.size := fun x hx => by simpa using hQ x hx
    have := hL _ ((npc_iff _ _).2 (gpc_inner hD hB hin hQ')) (by
      rcases hcorner with ⟨x, hx, rfl | rfl⟩ | ⟨x, hx, rfl | rfl⟩
      · left; simp [List.head?_map, Option.mem_def.1 hx]
      · right; right; left; simp [List.head?_map, Option.mem_def.1 hx]
      · right; left; simp [List.getLast?_map, Option.mem_def.1 hx]
      · right; right; right; simp [List.getLast?_map, Option.mem_def.1 hx])
    simpa using this
  exact block_count (Adj := fun x y => ∃ c, blkAdj (subst D B) c x y)
    (fun x y h hx hy => sub_hout hD hB h hx hy) (fun x y h hx hy => sub_hin hD hB h hx hy) hL2 hP.1
    (galt_chain _ _ hP.2) (by omega) (by simp; omega) (by simp; omega)
    (fun s Q t hst hQ hc => key Q ⟨s, t, hst⟩ hQ hc)
    (fun s Q t hst hQ h1 _ => key Q ⟨s, t, hst⟩ hQ (Or.inl h1))

theorem nest_count {P : List ℕ} (hP : GPC (blkAdj (subst D B)) P) (h2 : 2 ≤ P.length) :
    P.length ≤ P.countP (fun x => decide (1 ≤ x ∧ x ≤ B.size)) + (D.size - 2) := by
  have hlt := elems_lt (subst_isBlock hD hB) ((nalt_iff _ _ _).2 hP.2) h2
  refine len_le_countP_add _ P (outside_count hD (hP.1.filter _) hB.1
    (fun x hx => hlt x (List.mem_filter.1 hx).1) (fun x hx => ?_))
  have := (List.mem_filter.1 hx).2; simp at this; omega

/-- **Lemma NEST_k**, L: L(D[B]) ≤ L(B) + |D| − 1. -/
theorem nest_L {L : ℕ} (hL : LLe B L) (hL2 : 2 ≤ L) : LLe (subst D B) (L + D.size - 1) := by
  intro P hP hend
  rw [npc_iff] at hP
  have hb := hB.1; have h4 := hD.2.1
  by_cases h2 : 2 ≤ P.length
  swap
  · omega
  have hcnt := nest_count hD hB hP h2
  have hN : (subst D B).size - 1 = D.size + B.size - 3 := by rw [subst_size]; omega
  rw [hN] at hend
  have hout : ∀ x, (P.head? = some x ∨ P.getLast? = some x) → (x = 0 ∨ x = D.size + B.size - 3) →
      decide (1 ≤ x ∧ x ≤ B.size) = false := by
    intro x _ hx; simp; omega
  rcases nest_out hD hB hL hL2 hP with hall | hc | ⟨hc, -⟩ | ⟨-, ⟨x, hx, hxi, -⟩, ⟨y, hy, hyi, -⟩⟩
  · exfalso
    rcases hend with h | h | h | h
    · have := hall 0 (head_mem h); simp at this
    · have := hall 0 (last_mem h); simp at this
    · have := hall _ (head_mem h); simp at this; omega
    · have := hall _ (last_mem h); simp at this; omega
  · omega
  · omega
  · exfalso
    have hx' := Option.mem_def.1 hx; have hy' := Option.mem_def.1 hy
    rcases hend with h | h | h | h
    · rw [h] at hx'; cases hx'; simp at hxi
    · rw [h] at hy'; cases hy'; simp at hyi
    · rw [h] at hx'; cases hx'; simp at hxi; omega
    · rw [h] at hy'; cases hy'; simp at hyi; omega

/-- **Lemma NEST_k**, ρ: ρ(D[B]) ≤ max(ρ(B), 2L(B) + |D| − 2). -/
theorem nest_rho {L ρ : ℕ} (hL : LLe B L) (hL2 : 2 ≤ L) (hρ : RhoLe B ρ) :
    RhoLe (subst D B) (max ρ (2 * L + D.size - 2)) := by
  intro P hP
  rw [npc_iff] at hP
  have hb := hB.1; have h4 := hD.2.1
  by_cases h2 : 2 ≤ P.length
  swap
  · omega
  have hcnt := nest_count hD hB hP h2
  rcases nest_out hD hB hL hL2 hP with hall | hc | ⟨hc, -⟩ | ⟨hc, -⟩
  · have := hρ _ ((npc_iff _ _).2 (gpc_inner hD hB (fun x hx => by simpa using hall x hx) hP))
    simp only [List.length_map] at this; omega
  · omega
  · omega
  · omega

end Sub

end DK
end RhoMinK
