/-
# Q-RM-K.8 — Proposition PHI: Φ maps door gadgets with k colours to door gadgets with k + 1

Numbering of Φ(D) (`Defs/Door`), `m = |D|`: u = 0; inner x₀′, x₁′, R′, v′ = 1, …, m − 1;
u′ = m; s = m + 1; outer R°, v = m + 2, …, 2m − 2. Colour `0` is the new door path
`0, 1, …, 2m − 2`; colour `c + 1` is D's colour `c` with the slot replaced by the inner copy
(renamed by `iota`) followed by s.
-/
import RhoMinK.Rows.Q_RM_K_8.Bounds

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

/-! ### Steps of the paths of Φ(D) -/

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

theorem ren_lt {m a : ℕ} (ha1 : a ≠ 1) (ha2 : a ≠ 2) : ren (m - 1) a = 0 ∧ a = 0 ∨ m + 2 ≤ ren (m - 1) a ∧ ren (m - 1) a = a + (m - 1) := by
  unfold ren; split_ifs with h
  · exact Or.inl ⟨rfl, h⟩
  · right; constructor <;> omega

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

/-! ### The colours of G⁺(Φ(D)) -/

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

/-! ### Φ(D) is a door gadget: numbering, (G1), (G2) -/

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

/-! ### (G3) for Φ(D): the edges near the inner copy -/

/-- κ̃: the inner copy back to D (u′ = m ↦ 0, the other inner vertices keep their names). -/
def kap (m x : ℕ) : ℕ := if x = m then 0 else x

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

/-! ### (G3) for Φ(D): the proof -/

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
