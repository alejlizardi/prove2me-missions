/-
# Q-RM-K.2 — proof (Theorem DET)

Written proof: `RM-K/FINDINGS.md#R1.3` (gadget W(k), Lemma D1, chain C(k, K; r), Lemma D2, DET).

Construction (`DET.chain`). `L = 3k − 2`, `K = ⌊(n − 1)/(3k − 1)⌋`, `nb = n − K`. Labels: the
backbone is `0, …, nb − 1` in line order (copy `j` spans `j·L, …, j·L + L`, the cut vertices are
the multiples of `L` up to `K·L`, the tail is `K·L + 1, …, nb − 1`); the detour of copy `j` is
`nb + j`. Colour `c` runs along the backbone and passes through the detour of each copy between
`j·L + 3c` and `j·L + 3c + 1` (gap `g = 3c`, as in R1.3). `DET.pos` is its position function;
`DET.edge_of_pos` reads off the edges: backbone steps `x, x ± 1`, and detour `nb + j` joined to
`j·L + 3c`, `j·L + 3c + 1` in colour `c` only.

Bound. The written proof's D2 (a path meeting pieces on both sides of copy `j` passes through
`z_j`, `B_j°`, `z_{j+1}`, and D1 then removes a vertex) is replaced here by an equivalent local
form that avoids the cut-vertex decomposition (`DET.copy`): for every copy `j` and PC path `Q`,
either `Q` misses a vertex of `B_j°`, or an END of `Q` lies in `B_j°`. Proof: if the detour
`d_j` is in `Q` and is not an end, its two `Q`-neighbours carry different colours, so (the D1
step) they are backbone vertices `α < γ` of copy `j` with `γ − α ≥ 2`. If `α + 1 ∈ Q`, it lies on
one side of `d_j` in `Q`; from there to the end of `Q` on that side the path avoids `α`, `γ`,
`d_j`, and a step from a backbone vertex strictly inside `(α, γ)` that avoids them stays strictly
inside (`DET.escape`). So that end of `Q` is in `(α, γ) ⊆ B_j°`. Since `Q` has two ends and the
`B_j°` are disjoint, at most two copies are fully covered, and `Q` misses at least `K − 2`
vertices (`DET.count`): `|Q| + K ≤ n + 2`. This is the count of the written proof's DET.
-/
import RhoMinK.Rows.Q_RM_K_2.Stmt

namespace RhoMinK
namespace DET

/-- Position on path `c` of vertex `x`. Labels: backbone `0, …, nb − 1` in line order (copy `j`
is `j·L, …, j·L + L`; the tail is `K·L, …, nb − 1`), detour of copy `j` is `nb + j`. -/
def pos (K L nb c x : ℕ) : ℕ :=
  if x < K * L then x + x / L + (if 3 * c < x % L then 1 else 0)
  else if x < nb then x + K
  else (x - nb) * (L + 1) + 3 * c + 1

theorem sep {j j' L : ℕ} (h : j < j') : j * L + L ≤ j' * L := by
  have := Nat.mul_le_mul_right L (Nat.succ_le_of_lt h)
  simpa [Nat.succ_mul] using this

theorem pos_cases {K L nb c x : ℕ} (hL : 0 < L) (_hnb : K * L < nb) (hx : x < nb + K) :
    (∃ j t, j < K ∧ t < L ∧ x = j * L + t ∧
        pos K L nb c x = j * L + t + j + (if 3 * c < t then 1 else 0)) ∨
    (K * L ≤ x ∧ x < nb ∧ pos K L nb c x = x + K) ∨
    (∃ j, j < K ∧ x = nb + j ∧ pos K L nb c x = j * L + j + 3 * c + 1) := by
  unfold pos
  by_cases h1 : x < K * L
  · left
    refine ⟨x / L, x % L, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm]), Nat.mod_lt _ hL,
      (Nat.div_add_mod' x L).symm, ?_⟩
    rw [if_pos h1]
    have := Nat.div_add_mod' x L
    omega
  · by_cases h2 : x < nb
    · right; left
      refine ⟨by omega, h2, ?_⟩
      rw [if_neg h1, if_pos h2]
    · right; right
      refine ⟨x - nb, by omega, by omega, ?_⟩
      rw [if_neg h1, if_neg h2, Nat.mul_succ]

theorem pos_lt {K L nb c x : ℕ} (hL : 0 < L) (hnb : K * L < nb) (hc : 3 * c + 1 ≤ L)
    (hx : x < nb + K) : pos K L nb c x < nb + K := by
  rcases pos_cases (c := c) hL hnb hx with ⟨j, t, hj, ht, rfl, hp⟩ | ⟨h1, h2, hp⟩ | ⟨j, hj, rfl, hp⟩
  · have := sep (L := L) hj; rw [hp]; split_ifs <;> omega
  · omega
  · have := sep (L := L) hj; omega

theorem pos_inj {K L nb c x y : ℕ} (hL : 0 < L) (hnb : K * L < nb) (hc : 3 * c + 1 ≤ L)
    (hx : x < nb + K) (hy : y < nb + K) (h : pos K L nb c x = pos K L nb c y) : x = y := by
  rcases pos_cases (c := c) hL hnb hx with ⟨j, t, hj, ht, rfl, hp⟩ | ⟨h1, h2, hp⟩ | ⟨j, hj, rfl, hp⟩ <;>
  rcases pos_cases (c := c) hL hnb hy with ⟨j', t', hj', ht', rfl, hq⟩ | ⟨h1', h2', hq⟩ |
    ⟨j', hj', rfl, hq⟩ <;> rw [hp, hq] at h <;>
  first
  | (have := sep (L := L) hj; have := sep (L := L) hj'
     rcases lt_trichotomy j j' with hjj | rfl | hjj
     · have := sep (L := L) hjj; (try split_ifs at h) <;> omega
     · (try split_ifs at h) <;> omega
     · have := sep (L := L) hjj; (try split_ifs at h) <;> omega)
  | (have := sep (L := L) hj; (try split_ifs at h) <;> omega)
  | (have := sep (L := L) hj'; (try split_ifs at h) <;> omega)
  | omega

/-- The edges of the chain, on labels: backbone steps, and detour `nb + j` to `j·L + 3c` or
`j·L + 3c + 1` in colour `c` (one orientation). -/
def Edge (K L nb c x y : ℕ) : Prop :=
  (x < nb ∧ y < nb ∧ (x + 1 = y ∨ y + 1 = x)) ∨
  (∃ j < K, x = nb + j ∧ (y = j * L + 3 * c ∨ y = j * L + 3 * c + 1)) ∨
  (∃ j < K, y = nb + j ∧ (x = j * L + 3 * c ∨ x = j * L + 3 * c + 1))

theorem edge_of_pos {K L nb c x y : ℕ} (hL : 0 < L) (hnb : K * L < nb) (hc : 3 * c + 1 ≤ L)
    (hx : x < nb + K) (hy : y < nb + K) (h : pos K L nb c x + 1 = pos K L nb c y) :
    Edge K L nb c x y := by
  unfold Edge
  rcases pos_cases (c := c) hL hnb hx with ⟨j, t, hj, ht, rfl, hp⟩ | ⟨h1, h2, hp⟩ | ⟨j, hj, rfl, hp⟩ <;>
  rcases pos_cases (c := c) hL hnb hy with ⟨j', t', hj', ht', rfl, hq⟩ | ⟨h1', h2', hq⟩ |
    ⟨j', hj', rfl, hq⟩ <;> rw [hp, hq] at h
  · have := sep (L := L) hj; have := sep (L := L) hj'
    left
    rcases lt_trichotomy j j' with hjj | rfl | hjj
    · have := sep (L := L) hjj; split_ifs at h <;> omega
    · split_ifs at h <;> omega
    · have := sep (L := L) hjj; split_ifs at h <;> omega
  · have := sep (L := L) hj; left; split_ifs at h <;> omega
  · have := sep (L := L) hj; have := sep (L := L) hj'
    right; right; refine ⟨j', hj', rfl, ?_⟩
    rcases lt_trichotomy j j' with hjj | rfl | hjj
    · have := sep (L := L) hjj; split_ifs at h <;> omega
    · split_ifs at h <;> omega
    · have := sep (L := L) hjj; split_ifs at h <;> omega
  · have := sep (L := L) hj'; split_ifs at h <;> omega
  · left; omega
  · have := sep (L := L) hj'; omega
  · have := sep (L := L) hj; have := sep (L := L) hj'
    right; left; refine ⟨j, hj, rfl, ?_⟩
    rcases lt_trichotomy j j' with hjj | rfl | hjj
    · have := sep (L := L) hjj; split_ifs at h <;> omega
    · split_ifs at h <;> omega
    · have := sep (L := L) hjj; split_ifs at h <;> omega
  · have := sep (L := L) hj; right; left; refine ⟨j, hj, rfl, ?_⟩; omega
  · have := sep (L := L) hj; have := sep (L := L) hj'
    rcases lt_trichotomy j j' with hjj | rfl | hjj
    · have := sep (L := L) hjj; omega
    · omega
    · have := sep (L := L) hjj; omega

/-- The chain `C(k, K; r)` on `Fin n` (`L = 3k − 2`, `nb = n − K` backbone vertices, `r = nb − K·L − 1`):
colour `c` has the position function `pos K L nb c`. -/
noncomputable def chain (k K n : ℕ) (hk : 2 ≤ k) (hn : K * (3 * k - 2) < n - K) :
    Fin k → Equiv.Perm (Fin n) := fun c =>
  Equiv.ofBijective
    (fun x : Fin n => ⟨pos K (3 * k - 2) (n - K) c x,
      by have := pos_lt (c := c.val) (x := x.val) (by omega) hn (by omega) (by omega); omega⟩)
    (Finite.injective_iff_bijective.1 fun x y h => Fin.ext <|
      pos_inj (c := c.val) (by omega) hn (by omega) (by omega) (by omega) (Fin.mk.inj_iff.1 h))

theorem chain_apply {k K n : ℕ} (hk : 2 ≤ k) (hn : K * (3 * k - 2) < n - K) (c : Fin k) (x : Fin n) :
    (chain k K n hk hn c x).val = pos K (3 * k - 2) (n - K) c x := rfl

theorem edge_symm {K L nb c x y : ℕ} (h : Edge K L nb c x y) : Edge K L nb c y x := by
  rcases h with ⟨h1, h2, h3⟩ | h | h
  · exact Or.inl ⟨h2, h1, h3.symm⟩
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

theorem kadj_edge {k K n : ℕ} (hk : 2 ≤ k) (hn : K * (3 * k - 2) < n - K) {c : Fin k} {x y : Fin n}
    (h : KAdj (chain k K n hk hn) c x y) : Edge K (3 * k - 2) (n - K) c x y := by
  unfold KAdj at h
  rw [chain_apply, chain_apply] at h
  rcases h with h | h
  · exact edge_of_pos (by omega) hn (by omega) (by omega) (by omega) h
  · exact edge_symm (edge_of_pos (by omega) hn (by omega) (by omega) (by omega) h)

section Lists
variable {k n : ℕ}

theorem kalt_chain (H : Fin k → Equiv.Perm (Fin n)) :
    ∀ (p : Option (Fin k)) (l : List (Fin n)), KAlt H p l →
      l.IsChain (fun u v => ∃ c, KAdj H c u v)
  | _, [], _ => List.IsChain.nil
  | _, [_], _ => List.IsChain.singleton _
  | _, _ :: _ :: _, ⟨c, _, hc, h⟩ => List.isChain_cons_cons.2 ⟨⟨c, hc⟩, kalt_chain H _ _ h⟩

theorem kalt_tail (H : Fin k → Equiv.Perm (Fin n)) {p : Option (Fin k)} {x : Fin n} :
    ∀ {l : List (Fin n)}, KAlt H p (x :: l) → ∃ q, KAlt H q l
  | [], _ => ⟨none, trivial⟩
  | _ :: _, ⟨c, _, _, h⟩ => ⟨some c, h⟩

/-- The two edges at an inner vertex `d` of a PC path have different colours. -/
theorem kalt_mid (H : Fin k → Equiv.Perm (Fin n)) {a d b : Fin n} {l₂ : List (Fin n)} :
    ∀ (l₁ : List (Fin n)) (p : Option (Fin k)), KAlt H p (l₁ ++ a :: d :: b :: l₂) →
      ∃ c₁ c₂, c₁ ≠ c₂ ∧ KAdj H c₁ a d ∧ KAdj H c₂ d b
  | [], _, ⟨c₁, _, h₁, c₂, h, h₂, _⟩ => ⟨c₁, c₂, fun e => h (e ▸ rfl), h₁, h₂⟩
  | _ :: l₁, _, h => by
    obtain ⟨q, hq⟩ := kalt_tail H h
    exact kalt_mid H l₁ q hq

/-- A walk that starts being `P`-good stays `P`-good while it avoids `E`: the last vertex of a
walk avoiding `E` that contains a `P`-vertex is a `P`-vertex. -/
theorem escape {α : Type*} {R : α → α → Prop} {P E : α → Prop}
    (step : ∀ u v, R u v → P u → ¬ E v → P v) :
    ∀ l : List α, l.IsChain R → (∀ y ∈ l, ¬ E y) → ∀ x ∈ l, P x →
      ∃ e, l.getLast? = some e ∧ P e
  | [], _, _, _, hx, _ => absurd hx List.not_mem_nil
  | [y], _, _, x, hx, hP => ⟨y, rfl, by rw [List.mem_singleton] at hx; exact hx ▸ hP⟩
  | y :: z :: l, hc, hE, x, hx, hP => by
    rw [List.isChain_cons_cons] at hc
    have hE' : ∀ w ∈ z :: l, ¬ E w := fun w hw => hE w (List.mem_cons_of_mem _ hw)
    rw [List.getLast?_cons_cons]
    rcases List.mem_cons.1 hx with rfl | hx'
    · exact escape step (z :: l) hc.2 hE' z List.mem_cons_self
        (step _ _ hc.1 hP (hE z (by simp)))
    · exact escape step (z :: l) hc.2 hE' x hx' hP

/-- Counting: if every copy `j < K` owns (via `idx`) a vertex missed by `Q` or an end of `Q`,
then `|Q| + K ≤ n + 2`. -/
theorem count {K : ℕ} {Q : List (Fin n)} (hQ : Q.Nodup) (idx : Fin n → ℕ)
    (h : ∀ j < K, ∃ v, idx v = j ∧ (v ∉ Q ∨ Q.head? = some v ∨ Q.getLast? = some v)) :
    Q.length + K ≤ n + 2 := by
  classical
  set E : List (Fin n) := Q.head?.toList ++ Q.getLast?.toList with hEdef
  have hE : E.toFinset.card ≤ 2 := by
    refine (List.toFinset_card_le _).trans ?_
    simp only [E, List.length_append]
    cases Q.head? <;> cases Q.getLast? <;> simp
  have hsub : Finset.range K ⊆ (Q.toFinsetᶜ ∪ E.toFinset).image idx := by
    intro j hj
    obtain ⟨v, rfl, hv⟩ := h j (Finset.mem_range.1 hj)
    refine Finset.mem_image_of_mem _ ?_
    rcases hv with hv | hv | hv
    · simp [hv]
    · simp [E, hv]
    · simp [E, hv]
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_image_le (s := Q.toFinsetᶜ ∪ E.toFinset) (f := idx)
  have h3 := Finset.card_union_le Q.toFinsetᶜ E.toFinset
  have h4 : Q.toFinsetᶜ.card = n - Q.length := by
    rw [Finset.card_compl, Fintype.card_fin, List.toFinset_card_of_nodup hQ]
  have h5 : Q.length ≤ n := by
    rw [← List.toFinset_card_of_nodup hQ]; exact (Finset.card_le_univ _).trans (by simp)
  simp only [Finset.card_range] at h1
  omega

end Lists

/-- A neighbour of the detour `nb + j` is `j·L + 3c` or `j·L + 3c + 1`. -/
theorem det_nbr {K L nb c j x : ℕ} (hnb : K * L < nb) (hc : 3 * c + 1 ≤ L) (hj : j < K)
    (h : Edge K L nb c x (nb + j)) : x = j * L + 3 * c ∨ x = j * L + 3 * c + 1 := by
  rcases h with ⟨-, h, -⟩ | ⟨j', hj', rfl, h⟩ | ⟨j', -, h, hx⟩
  · omega
  · have := sep (L := L) hj'; omega
  · obtain rfl : j' = j := by omega
    exact hx

/-- The copy owning a vertex: `x / L` on the backbone, `j` for the detour `nb + j`. -/
def idx (L nb x : ℕ) : ℕ := if x < nb then x / L else x - nb

theorem idx_int {L nb j x : ℕ} (hx : x < nb) (h1 : j * L < x) (h2 : x < j * L + L) :
    idx L nb x = j := by
  rw [idx, if_pos hx]
  exact Nat.div_eq_of_lt_le h1.le (by rw [Nat.succ_mul]; exact h2)

theorem idx_det {L nb j : ℕ} : idx L nb (nb + j) = j := by
  rw [idx, if_neg (by omega)]; omega

/-- **Per copy (Lemmas D1, D2 in the form used here).** For every copy `j < K` and every PC path
`Q` of the chain, `Q` misses a vertex of the interior `B_j°` of copy `j` (its backbone vertices
strictly between `j·L` and `j·L + L`, and its detour), or an end of `Q` lies in `B_j°`. -/
theorem copy {k K n : ℕ} (hk : 2 ≤ k) (hn : K * (3 * k - 2) < n - K) {Q : List (Fin n)}
    (hQ : IsKPC (chain k K n hk hn) Q) {j : ℕ} (hj : j < K) :
    ∃ v : Fin n, idx (3 * k - 2) (n - K) v = j ∧
      (v ∉ Q ∨ Q.head? = some v ∨ Q.getLast? = some v) := by
  set H := chain k K n hk hn with hH
  have hcL : ∀ c : Fin k, 3 * c.val + 1 ≤ 3 * k - 2 := fun c => by omega
  have hsepK := sep (L := 3 * k - 2) hj
  let d : Fin n := ⟨n - K + j, by omega⟩
  by_cases hd : d ∈ Q
  swap
  · exact ⟨d, idx_det, Or.inl hd⟩
  obtain ⟨l₁, l₂, hQe⟩ := List.append_of_mem hd
  rcases List.eq_nil_or_concat l₁ with rfl | ⟨l₁, a, rfl⟩
  · exact ⟨d, idx_det, Or.inr (Or.inl (by simp [hQe]))⟩
  rcases l₂ with _ | ⟨b, l₂⟩
  · exact ⟨d, idx_det, Or.inr (Or.inr (by simp [hQe]))⟩
  rw [List.concat_eq_append, List.append_assoc, List.singleton_append] at hQe
  subst hQe
  obtain ⟨c₁, c₂, hne, h₁, h₂⟩ := kalt_mid H l₁ none hQ.2
  have ha := det_nbr hn (hcL c₁) hj (kadj_edge hk hn h₁)
  have hb := det_nbr hn (hcL c₂) hj (edge_symm (kadj_edge hk hn h₂))
  have hne' : c₁.val ≠ c₂.val := Fin.val_ne_of_ne hne
  have hc₁ := hcL c₁
  have hc₂ := hcL c₂
  -- the lower and the upper neighbour of the detour, at least 2 apart
  set α := min a.val b.val with hα
  set γ := max a.val b.val with hγ
  have hαγ : j * (3 * k - 2) ≤ α ∧ α + 2 ≤ γ ∧ γ ≤ j * (3 * k - 2) + (3 * k - 2) := by omega
  let w : Fin n := ⟨α + 1, by omega⟩
  have hwj : idx (3 * k - 2) (n - K) w = j := idx_int (by simp [w]; omega) (by simp [w]; omega)
    (by simp [w]; omega)
  by_cases hw : w ∈ l₁ ++ a :: d :: b :: l₂
  swap
  · exact ⟨w, hwj, Or.inl hw⟩
  -- duplicate-freeness
  have hnd := hQ.1
  rw [List.nodup_append] at hnd
  obtain ⟨-, hnd2, hdisj⟩ := hnd
  have hA : a ∉ l₂ := fun h => (List.nodup_cons.1 hnd2).1 (by simp [h])
  have hD : d ∉ l₂ := fun h => (List.nodup_cons.1 (List.nodup_cons.1 hnd2).2).1 (by simp [h])
  have hB : b ∉ l₂ := (List.nodup_cons.1 (List.nodup_cons.1 (List.nodup_cons.1 hnd2).2).2).1
  -- the walk confined to the open gap (α, γ)
  let P : Fin n → Prop := fun v => v.val < n - K ∧ α < v.val ∧ v.val < γ
  let E : Fin n → Prop := fun v => v = a ∨ v = b ∨ v = d
  let R : Fin n → Fin n → Prop := fun u v => ∃ c, KAdj H c u v
  have step : ∀ u v, R u v → P u → ¬ E v → P v := by
    rintro u v ⟨c, hc⟩ hu hv
    simp only [E, not_or] at hv
    obtain ⟨hva, hvb, hvd⟩ := hv
    have hva' : v.val ≠ a.val := fun h => hva (Fin.ext h)
    have hvb' : v.val ≠ b.val := fun h => hvb (Fin.ext h)
    have hvd' : v.val ≠ n - K + j := fun h => hvd (Fin.ext h)
    have hcc := hcL c
    simp only [P] at hu ⊢
    rcases kadj_edge hk hn hc with ⟨-, -, h3⟩ | ⟨j', -, hu', -⟩ | ⟨j', hj', hv', hu'⟩
    · omega
    · omega
    · rcases lt_trichotomy j' j with hjj | rfl | hjj
      · have := sep (L := 3 * k - 2) hjj; omega
      · omega
      · have := sep (L := 3 * k - 2) hjj; omega
  have hPw : P w := by simp only [P, w]; omega
  have hch := kalt_chain H none _ hQ.2
  rw [List.isChain_append] at hch
  have hRsymm : ∀ ⦃u v⦄, R u v → R v u := fun u v ⟨c, h⟩ => ⟨c, by unfold KAdj at h ⊢; exact h.symm⟩
  have hwa : w ≠ a := fun h => by have := congrArg Fin.val h; simp [w] at this; omega
  have hwb : w ≠ b := fun h => by have := congrArg Fin.val h; simp [w] at this; omega
  have hwd : w ≠ d := fun h => by have := congrArg Fin.val h; simp [w, d] at this; omega
  have hmem : w ∈ l₁ ∨ w ∈ l₂ := by simpa [hwa, hwb, hwd] using hw
  have hint : ∀ e : Fin n, P e → idx (3 * k - 2) (n - K) e = j := fun e he =>
    idx_int he.1 (by omega) (by omega)
  rcases hmem with hw1 | hw2
  · -- towards the head of Q
    have hc1 : (l₁.reverse).IsChain R := List.isChain_reverse.2 (hch.1.imp fun u v h => hRsymm h)
    obtain ⟨e, he, hPe⟩ := escape step l₁.reverse hc1
      (fun y hy => by
        have hy' := List.mem_reverse.1 hy
        simp only [E, not_or]
        exact ⟨hdisj y hy' a (by simp), hdisj y hy' b (by simp), hdisj y hy' d (by simp)⟩)
      w (List.mem_reverse.2 hw1) hPw
    rw [List.getLast?_reverse] at he
    exact ⟨e, hint e hPe, Or.inr (Or.inl (by rw [List.head?_append, he]; rfl))⟩
  · -- towards the last vertex of Q
    have hc2 : l₂.IsChain R := hch.2.1.tail.tail.tail
    obtain ⟨e, he, hPe⟩ := escape step l₂ hc2
      (fun y hy => by
        simp only [E, not_or]
        exact ⟨fun h => hA (h ▸ hy), fun h => hB (h ▸ hy), fun h => hD (h ▸ hy)⟩)
      w hw2 hPw
    refine ⟨e, hint e hPe, Or.inr (Or.inr ?_)⟩
    rw [List.getLast?_append]
    have : (a :: d :: b :: l₂).getLast? = some e := by
      rcases l₂ with _ | ⟨z, l⟩
      · simp at he
      · simpa [List.getLast?_cons_cons] using he
    rw [this]; rfl

/-- Every PC path of the chain has at most `n + 2 − K` vertices. -/
theorem length_le {k K n : ℕ} (hk : 2 ≤ k) (hn : K * (3 * k - 2) < n - K) {Q : List (Fin n)}
    (hQ : IsKPC (chain k K n hk hn) Q) : Q.length + K ≤ n + 2 :=
  count hQ.1 (fun v => idx (3 * k - 2) (n - K) v) fun _ hj => copy hk hn hQ hj

/-- `ρ` of the chain is at most `n + 2 − K`. -/
theorem rhoK_chain {k K n : ℕ} (hk : 2 ≤ k) (hn : K * (3 * k - 2) < n - K) :
    rhoK (chain k K n hk hn) + K ≤ n + 2 := by
  by_cases h0 : rhoK (chain k K n hk hn) = 0
  · rw [h0]; omega
  · obtain ⟨f, hf⟩ := Nat.findGreatest_of_ne_zero rfl h0
    have := length_le hk hn hf
    rwa [List.length_ofFn] at this

end DET

open DET in
/-- **Theorem DET** (Q-RM-K.2). -/
theorem q_rm_k_2 : Stmt_Q_RM_K_2 := by
  have det : ∀ k n : ℕ, 2 ≤ k → 1 ≤ n → rhoMinK k n + (n - 1) / (3 * k - 1) ≤ n + 2 := by
    intro k n hk hn1
    set K := (n - 1) / (3 * k - 1) with hKdef
    have h1 : K * (3 * k - 1) ≤ n - 1 := Nat.div_mul_le_self (n - 1) (3 * k - 1)
    have h2 : K * (3 * k - 1) = K * (3 * k - 2) + K := by
      rw [show 3 * k - 1 = (3 * k - 2) + 1 by omega, Nat.mul_succ]
    have hn : K * (3 * k - 2) < n - K := by omega
    have := rhoK_chain hk hn
    have hle : rhoMinK k n ≤ rhoK (chain k K n hk hn) :=
      Finset.inf'_le _ (Finset.mem_univ _)
    omega
  refine ⟨det, fun k hk C => ⟨(C + 3) * (3 * k - 1) + 1, by omega, ?_⟩⟩
  have h := det k ((C + 3) * (3 * k - 1) + 1) hk (by omega)
  rw [Nat.add_sub_cancel, Nat.mul_div_cancel _ (by omega)] at h
  omega

end RhoMinK
