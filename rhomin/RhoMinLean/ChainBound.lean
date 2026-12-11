/-
# Theorem N (NEST §5) for an abstract chain, by counting per piece

|Q| ≤ [z₀ ∈ Q] + Σ_j (|Q ∩ M_j| + [z_{j+1} ∈ Q]); a piece containing no end of Q contributes ≤ 2 (`pass`),
a piece containing an end contributes ≤ L + 4 (`endp`), and only two pieces contain ends. If both ends lie in
one interior, `inside` bounds the whole path.

* `chainR` (R1): ρ ≤ max(max(R*, M₂* + 1), 2K + 2L* + 5).
* `chainL` (R2, L): paths with an end at z₀ or z_K: ≤ 2K + L* + 3.
* `chainM` (R2, M₂): two disjoint paths with ends at z₀ and z_K: ≤ 2K + 2L* + 7 (NEST: + 8).
-/
import RhoMinLean.Piece
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace RhoMin

variable {A : ℕ → ℕ → Prop} {C : ChainData}

/-- The ends of a list (first, last). -/
def ends (Q : List ℕ) : List ℕ := Q.head?.toList ++ Q.getLast?.toList

theorem isEnd_iff_mem_ends {x : ℕ} {Q : List ℕ} : IsEnd x Q ↔ x ∈ ends Q := by
  simp [IsEnd, ends]

theorem ends_length (Q : List ℕ) : (ends Q).length ≤ 2 := by
  unfold ends; cases Q.head? <;> cases Q.getLast? <;> simp

/-- Covering: every vertex of the chain is z₀, in some `M j`, or some `z (j+1)`. -/
theorem length_le_sum (hC : IsChain A C) :
    ∀ Q : List ℕ, (∀ x ∈ Q, x ∈ C.X) →
      Q.length ≤ cnt {C.z 0} Q + ∑ j ∈ Finset.range C.K, (cnt (C.M j) Q + cnt {C.z (j + 1)} Q)
  | [], _ => by simp
  | x :: Q, hX => by
    have ih := length_le_sum hC Q (fun y hy => hX y (by simp [hy]))
    have hx : 1 ≤ (if x ∈ ({C.z 0} : Finset ℕ) then 1 else 0) + ∑ j ∈ Finset.range C.K,
        ((if x ∈ C.M j then 1 else 0) + (if x ∈ ({C.z (j + 1)} : Finset ℕ) then 1 else 0)) := by
      rcases hC.cover x (hX x (by simp)) with h | ⟨j, hj, h⟩
      · simp [h]
      · have : 1 ≤ (if x ∈ C.M j then 1 else 0) + (if x ∈ ({C.z (j + 1)} : Finset ℕ) then 1 else 0) := by
          rcases h with h | h <;> simp [h]
        have h2 := Finset.single_le_sum (f := fun j => (if x ∈ C.M j then 1 else 0) +
          (if x ∈ ({C.z (j + 1)} : Finset ℕ) then 1 else 0)) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.2 hj)
        omega
    simp only [cnt_cons, List.length_cons]
    rw [show (∑ j ∈ Finset.range C.K, (cnt (C.M j) Q + (if x ∈ C.M j then 1 else 0) +
        (cnt {C.z (j + 1)} Q + if x ∈ ({C.z (j + 1)} : Finset ℕ) then 1 else 0))) =
        ∑ j ∈ Finset.range C.K, (cnt (C.M j) Q + cnt {C.z (j + 1)} Q) +
        ∑ j ∈ Finset.range C.K, ((if x ∈ C.M j then 1 else 0) +
          (if x ∈ ({C.z (j + 1)} : Finset ℕ) then 1 else 0)) by
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro j _; omega]
    omega

/-- Each vertex lies in at most one `M j`. -/
theorem sum_ind_le_one (hC : IsChain A C) (x : ℕ) :
    ∑ j ∈ Finset.range C.K, (if x ∈ C.M j then 1 else 0) ≤ 1 := by
  suffices h : ∀ k ≤ C.K, ∑ j ∈ Finset.range k, (if x ∈ C.M j then 1 else 0) ≤ 1 from h _ le_rfl
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro hk
    rw [Finset.sum_range_succ]
    by_cases hxk : x ∈ C.M k
    · have h0 : ∑ j ∈ Finset.range k, (if x ∈ C.M j then 1 else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have hj' := Finset.mem_range.1 hj
        simp [hC.Mdisj k (by omega) j (by omega) (by omega) x hxk]
      rw [h0]; simp [hxk]
    · simp only [hxk, ite_false, Nat.add_zero]; exact ih (by omega)

theorem sum_cnt_le_length (hC : IsChain A C) :
    ∀ l : List ℕ, ∑ j ∈ Finset.range C.K, cnt (C.M j) l ≤ l.length
  | [] => by simp [cnt]
  | x :: l => by
    have ih := sum_cnt_le_length hC l
    have h1 := sum_ind_le_one hC x
    simp only [cnt_cons, Finset.sum_add_distrib, List.length_cons]
    omega

theorem sum_cnt_zero_of_out (hC : IsChain A C) {x : ℕ} (hx : ∀ j < C.K, x ∉ C.M j) :
    ∑ j ∈ Finset.range C.K, cnt (C.M j) [x] = 0 := by
  apply Finset.sum_eq_zero
  intro j hj
  simp [cnt, hx j (Finset.mem_range.1 hj)]

theorem cnt_single_le_one {Q : List ℕ} (hnd : Q.Nodup) (y : ℕ) : cnt {y} Q ≤ 1 :=
  cnt_le_one_of_subsingleton hnd y (fun x _ hx => by simpa using hx)

/-- The per-piece count for one path. -/
theorem piece_le (hC : IsChain A C) {L : ℕ} (hL : ∀ j < C.K, BoundL A (C.I j) (C.c j) (C.w j) L)
    {Q : List ℕ} (hnd : Q.Nodup) (hw : Walk A Q) (hX : ∀ x ∈ Q, x ∈ C.X)
    (hnot : ∀ j < C.K, ¬ ((∃ x ∈ Q.head?, x ∈ C.I j) ∧ (∃ y ∈ Q.getLast?, y ∈ C.I j)))
    {j : ℕ} (hj : j < C.K) :
    cnt (C.M j) Q + cnt {C.z (j + 1)} Q ≤ 2 + (L + 2) * cnt (C.M j) (ends Q) := by
  have hz := cnt_single_le_one hnd (C.z (j + 1))
  by_cases he : cnt (C.M j) (ends Q) = 0
  · have hout : ∀ x, IsEnd x Q → x ∉ C.M j := by
      intro x hx hxM
      rw [isEnd_iff_mem_ends] at hx
      simp only [cnt, List.countP_eq_zero, decide_eq_true_eq] at he
      exact he x hx hxM
    have := (pass hC hj hnd hw hX hout).1
    rw [he]; omega
  · have := (endp hC hj (hL j hj) hnd hw hX (hnot j hj)).2
    have h1 : 1 ≤ cnt (C.M j) (ends Q) := Nat.one_le_iff_ne_zero.2 he
    have h2 : (L + 2) * 1 ≤ (L + 2) * cnt (C.M j) (ends Q) := Nat.mul_le_mul_left _ h1
    omega

theorem sum_piece (K L : ℕ) (e : ℕ → ℕ) :
    ∑ j ∈ Finset.range K, (2 + (L + 2) * e j) = 2 * K + (L + 2) * ∑ j ∈ Finset.range K, e j := by
  induction K with
  | zero => simp
  | succ K ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, Nat.mul_add (L + 2)]; omega

/-- The core count. -/
theorem count_core (hC : IsChain A C) {L : ℕ} (hL : ∀ j < C.K, BoundL A (C.I j) (C.c j) (C.w j) L)
    {Q : List ℕ} (hnd : Q.Nodup) (hw : Walk A Q) (hX : ∀ x ∈ Q, x ∈ C.X)
    (hnot : ∀ j < C.K, ¬ ((∃ x ∈ Q.head?, x ∈ C.I j) ∧ (∃ y ∈ Q.getLast?, y ∈ C.I j))) :
    Q.length ≤ 1 + 2 * C.K + (L + 2) * ∑ j ∈ Finset.range C.K, cnt (C.M j) (ends Q) := by
  have h1 := length_le_sum hC Q hX
  have h2 : ∑ j ∈ Finset.range C.K, (cnt (C.M j) Q + cnt {C.z (j + 1)} Q) ≤
      ∑ j ∈ Finset.range C.K, (2 + (L + 2) * cnt (C.M j) (ends Q)) :=
    Finset.sum_le_sum (fun j hj => piece_le hC hL hnd hw hX hnot (Finset.mem_range.1 hj))
  rw [sum_piece] at h2
  have h3 := cnt_single_le_one hnd (C.z 0)
  omega

theorem I_sub_M (j : ℕ) {x : ℕ} (h : x ∈ C.I j) : x ∈ C.M j := by
  unfold ChainData.M; simp [h]

/-- **(R1).** -/
theorem chainR (hC : IsChain A C) {R L Mm : ℕ} (hR : ∀ j < C.K, BoundR A (C.I j) R)
    (hL : ∀ j < C.K, BoundL A (C.I j) (C.c j) (C.w j) L)
    (hM : ∀ j < C.K, BoundM A (C.I j) (C.c j) (C.w j) Mm) :
    BoundR A C.X (max (max R (Mm + 1)) (2 * C.K + 2 * L + 5)) := by
  intro Q hnd hw hX
  by_cases hboth : ∃ j < C.K, (∃ x ∈ Q.head?, x ∈ C.I j) ∧ (∃ y ∈ Q.getLast?, y ∈ C.I j)
  · obtain ⟨j, hj, ⟨x, hx, hxI⟩, ⟨y, hy, hyI⟩⟩ := hboth
    have := inside hC hj (hR j hj) (hM j hj) hnd hw hX
      (fun x' hx' => by rw [Option.mem_def] at hx hx'; rw [hx] at hx'; cases hx'; exact hxI)
      (fun y' hy' => by rw [Option.mem_def] at hy hy'; rw [hy] at hy'; cases hy'; exact hyI)
    exact this.trans (le_max_left _ _)
  · have hnot : ∀ j < C.K, ¬ ((∃ x ∈ Q.head?, x ∈ C.I j) ∧ (∃ y ∈ Q.getLast?, y ∈ C.I j)) :=
      fun j hj h => hboth ⟨j, hj, h⟩
    have h := count_core hC hL hnd hw hX hnot
    have hs := (sum_cnt_le_length hC (ends Q)).trans (ends_length Q)
    have : (L + 2) * ∑ j ∈ Finset.range C.K, cnt (C.M j) (ends Q) ≤ (L + 2) * 2 :=
      Nat.mul_le_mul_left _ hs
    refine le_max_of_le_right ?_
    omega


/-- A path with an end outside every `M j` has at most one end in the pieces. -/
theorem sum_ends_le_one (hC : IsChain A C) {Q : List ℕ} {z : ℕ} (hz : ∀ j < C.K, z ∉ C.M j)
    (hzQ : IsEnd z Q) : ∑ j ∈ Finset.range C.K, cnt (C.M j) (ends Q) ≤ 1 := by
  have hsplit : ∑ j ∈ Finset.range C.K, cnt (C.M j) (ends Q) =
      ∑ j ∈ Finset.range C.K, cnt (C.M j) Q.head?.toList +
      ∑ j ∈ Finset.range C.K, cnt (C.M j) Q.getLast?.toList := by
    simp only [ends, cnt_append, Finset.sum_add_distrib]
  have hlen : ∀ o : Option ℕ, o.toList.length ≤ 1 := fun o => by cases o <;> simp
  rcases hzQ with h | h
  · rw [hsplit, h]
    have h1 : ∑ j ∈ Finset.range C.K, cnt (C.M j) (some z).toList = 0 := sum_cnt_zero_of_out hC hz
    have h2 := (sum_cnt_le_length hC Q.getLast?.toList).trans (hlen _)
    omega
  · rw [hsplit, h]
    have h1 : ∑ j ∈ Finset.range C.K, cnt (C.M j) (some z).toList = 0 := sum_cnt_zero_of_out hC hz
    have h2 := (sum_cnt_le_length hC Q.head?.toList).trans (hlen _)
    omega

/-- A path with an end outside every `I j` does not have both ends in one interior. -/
theorem not_both_of_end {Q : List ℕ} {z : ℕ} (hz : ∀ j < C.K, z ∉ C.M j) (hzQ : IsEnd z Q) :
    ∀ j < C.K, ¬ ((∃ x ∈ Q.head?, x ∈ C.I j) ∧ (∃ y ∈ Q.getLast?, y ∈ C.I j)) := by
  rintro j hj ⟨⟨x, hx, hxI⟩, ⟨y, hy, hyI⟩⟩
  rcases hzQ with h | h
  · rw [Option.mem_def, h] at hx; cases hx; exact hz j hj (I_sub_M j hxI)
  · rw [Option.mem_def, h] at hy; cases hy; exact hz j hj (I_sub_M j hyI)

/-- **(R2), L.** -/
theorem chainL (hC : IsChain A C) {L : ℕ} (hL : ∀ j < C.K, BoundL A (C.I j) (C.c j) (C.w j) L) :
    BoundL A C.X (C.z 0) (C.z C.K) (2 * C.K + L + 3) := by
  intro Q hnd hw hX hend
  obtain ⟨z, hz, hzQ⟩ : ∃ z, (∀ j < C.K, z ∉ C.M j) ∧ IsEnd z Q := by
    rcases hend with h | h
    · exact ⟨_, fun j hj => hC.zM 0 (Nat.zero_le _) j hj, h⟩
    · exact ⟨_, fun j hj => hC.zM C.K le_rfl j hj, h⟩
  have h := count_core hC hL hnd hw hX (not_both_of_end hz hzQ)
  have hs := sum_ends_le_one hC hz hzQ
  have : (L + 2) * ∑ j ∈ Finset.range C.K, cnt (C.M j) (ends Q) ≤ (L + 2) * 1 :=
    Nat.mul_le_mul_left _ hs
  omega

theorem sum_piece2 (K L : ℕ) (e f : ℕ → ℕ) :
    ∑ j ∈ Finset.range K, (2 + (L + 3) * (e j + f j)) =
      2 * K + (L + 3) * ∑ j ∈ Finset.range K, e j + (L + 3) * ∑ j ∈ Finset.range K, f j := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Nat.mul_add (L + 3) (e K), Nat.mul_add (L + 3) _ (e K), Nat.mul_add (L + 3) _ (f K)]
    omega

/-- **(R2), M₂.** -/
theorem chainM (hC : IsChain A C) {L : ℕ} (hL : ∀ j < C.K, BoundL A (C.I j) (C.c j) (C.w j) L) :
    BoundM A C.X (C.z 0) (C.z C.K) (2 * C.K + 2 * L + 7) := by
  intro D₁ D₂ hnd1 hnd2 hw1 hw2 hX1 hX2 hdisj he1 he2
  have hz1 : ∀ j < C.K, C.z 0 ∉ C.M j := fun j hj => hC.zM 0 (Nat.zero_le _) j hj
  have hz2 : ∀ j < C.K, C.z C.K ∉ C.M j := fun j hj => hC.zM C.K le_rfl j hj
  have hndD : (D₁ ++ D₂).Nodup :=
    List.nodup_append.2 ⟨hnd1, hnd2, fun a ha b hb hab => hdisj a ha (hab ▸ hb)⟩
  have hXD : ∀ x ∈ D₁ ++ D₂, x ∈ C.X := by
    intro x hx; rcases List.mem_append.1 hx with h | h
    · exact hX1 x h
    · exact hX2 x h
  have hpiece : ∀ j ∈ Finset.range C.K, cnt (C.M j) (D₁ ++ D₂) + cnt {C.z (j + 1)} (D₁ ++ D₂) ≤
      2 + (L + 3) * (cnt (C.M j) (ends D₁) + cnt (C.M j) (ends D₂)) := by
    intro j hjr
    have hj := Finset.mem_range.1 hjr
    have hz := cnt_single_le_one hndD (C.z (j + 1))
    rw [cnt_append]
    have out_of : ∀ Q : List ℕ, cnt (C.M j) (ends Q) = 0 → ∀ x, IsEnd x Q → x ∉ C.M j := by
      intro Q h x hx hxM
      rw [isEnd_iff_mem_ends] at hx
      simp only [cnt, List.countP_eq_zero, decide_eq_true_eq] at h
      exact h x hx hxM
    have b1 : cnt (C.M j) D₁ ≤ if cnt (C.M j) (ends D₁) = 0 then 1 else L + 3 := by
      split_ifs with h
      · exact (pass hC hj hnd1 hw1 hX1 (out_of D₁ h)).1
      · exact (endp hC hj (hL j hj) hnd1 hw1 hX1 (not_both_of_end hz1 he1 j hj)).2
    have b2 : cnt (C.M j) D₂ ≤ if cnt (C.M j) (ends D₂) = 0 then 1 else L + 3 := by
      split_ifs with h
      · exact (pass hC hj hnd2 hw2 hX2 (out_of D₂ h)).1
      · exact (endp hC hj (hL j hj) hnd2 hw2 hX2 (not_both_of_end hz2 he2 j hj)).2
    have both : cnt (C.M j) (ends D₁) = 0 → cnt (C.M j) (ends D₂) = 0 →
        cnt (C.M j) D₁ + cnt (C.M j) D₂ ≤ 1 := by
      intro h1 h2
      have p1 := pass hC hj hnd1 hw1 hX1 (out_of D₁ h1)
      have p2 := pass hC hj hnd2 hw2 hX2 (out_of D₂ h2)
      by_contra hc
      have h3 : cnt (C.M j) D₁ ≠ 0 := by omega
      have h4 : cnt (C.M j) D₂ ≠ 0 := by omega
      exact hdisj _ (p1.2 h3).1 (p2.2 h4).1
    have m1 : cnt (C.M j) (ends D₁) ≠ 0 → L + 3 ≤ (L + 3) * cnt (C.M j) (ends D₁) :=
      fun h => Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h)
    have m2 : cnt (C.M j) (ends D₂) ≠ 0 → L + 3 ≤ (L + 3) * cnt (C.M j) (ends D₂) :=
      fun h => Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h)
    rw [Nat.mul_add]
    split_ifs at b1 b2 <;> omega
  have h1 := length_le_sum hC (D₁ ++ D₂) hXD
  have h2 := Finset.sum_le_sum hpiece
  rw [sum_piece2] at h2
  have h3 := cnt_single_le_one hndD (C.z 0)
  have s1 := Nat.mul_le_mul_left (L + 3) (sum_ends_le_one hC hz1 he1)
  have s2 := Nat.mul_le_mul_left (L + 3) (sum_ends_le_one hC hz2 he2)
  simp only [List.length_append] at h1
  omega

end RhoMin
