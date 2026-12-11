/-
# Theorem D: one round after the two sides are completely joined

Source: CT-EVEN, FINDINGS R3.1 (Theorem D).

Let `k ≥ 6` be even and let `H` be a graph with a 2-colouring `c` of its vertices (the two sides)
such that some `k`-path `R` of `H` alternates between the sides and some edge `uv` of `H` has both
ends on one side. If, for some `ρ ≥ 2`, every pair of vertices on different sides is an edge of
`H_ρ`, then `H_{ρ+1}` is complete (`proc_succ_eq_top_of_sides`).

In the source the colouring comes from a spanning tree of `H` through `R`, and the edge `uv` from the
fact that `H` is not bipartite. The Lean statement needs neither the tree nor connectivity, nor the
bound `|V(H)| ≥ k + 1`, and the vertex set may be infinite.

Status: 0 `sorry`, 0 `axiom`.
-/
import CycbpEven.ListPath

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

/-! ### Colours along an alternating path -/

theorem bool_eq_of_ne_ne {a b t : Bool} (ha : a ≠ t) (hb : b ≠ t) : a = b := by
  cases a <;> cases b <;> cases t <;> simp_all

theorem bool_flip {a b t : Bool} (h : a ≠ b) : (b = t ↔ ¬ a = t) := by
  cases a <;> cases b <;> cases t <;> simp_all

theorem bool_eq_iff {a b : Bool} (t : Bool) : a = b ↔ (a = t ↔ b = t) := by
  cases a <;> cases b <;> cases t <;> simp

theorem color_pathFn {c : V → Bool} {R : ℕ → V} {k : ℕ}
    (hRc : ∀ i, i + 1 < k → c (R i) ≠ c (R (i + 1))) :
    ∀ i, i < k → (c (R i) = c (R 0) ↔ i % 2 = 0)
  | 0, _ => by simp
  | i + 1, hi => by
    have ih := color_pathFn hRc i (by omega)
    rw [bool_flip (hRc i hi), ih]
    omega

/-- Along an alternating path, two vertices have the same colour iff their positions have the same
parity. -/
theorem same_color_pathFn {c : V → Bool} {R : ℕ → V} {k : ℕ}
    (hRc : ∀ i, i + 1 < k → c (R i) ≠ c (R (i + 1))) {s t : ℕ} (hs : s < k) (ht : t < k) :
    c (R s) = c (R t) ↔ s % 2 = t % 2 := by
  rw [bool_eq_iff (c (R 0)), color_pathFn hRc s hs, color_pathFn hRc t ht]
  omega

/-- The two sides of an alternating path on `2m + 2` vertices: `m + 1` vertices of each colour. -/
theorem exists_sides [DecidableEq V] {H : SimpleGraph V} {c : V → Bool} {R : ℕ → V} {a b : V}
    {m : ℕ} (hR : IsPathFn H (2 * m + 2) R a b)
    (hRc : ∀ i, i + 1 < 2 * m + 2 → c (R i) ≠ c (R (i + 1))) (τ : Bool) :
    ∃ SA SB : Finset V, SA.card = m + 1 ∧ SB.card = m + 1 ∧
      (∀ z ∈ SA, c z = τ ∧ ∃ i, i < 2 * m + 2 ∧ R i = z) ∧
      (∀ z ∈ SB, c z ≠ τ ∧ ∃ i, i < 2 * m + 2 ∧ R i = z) := by
  have hcard : ∀ p, p ≤ 1 →
      ((Finset.range (m + 1)).image (fun t => R (2 * t + p))).card = m + 1 := by
    intro p hp
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro s hs t ht e
    have hs' : s < m + 1 := by simpa using hs
    have ht' : t < m + 1 := by simpa using ht
    have := hR.inj _ _ (by omega) (by omega) e
    omega
  have hmem : ∀ p z, z ∈ (Finset.range (m + 1)).image (fun t => R (2 * t + p)) →
      ∃ t, t < m + 1 ∧ R (2 * t + p) = z := by
    intro p z hz
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨t, by simpa using ht, rfl⟩
  have h0 : ∀ t, t < m + 1 → c (R (2 * t)) = c (R 0) := fun t ht =>
    (color_pathFn hRc (2 * t) (by omega)).mpr (by omega)
  have h1 : ∀ t, t < m + 1 → c (R (2 * t + 1)) ≠ c (R 0) := fun t ht h => by
    have := (color_pathFn hRc (2 * t + 1) (by omega)).mp h
    omega
  by_cases hτ : c (R 0) = τ
  · refine ⟨_, _, hcard 0 (by omega), hcard 1 (by omega), fun z hz => ?_, fun z hz => ?_⟩
    · obtain ⟨t, ht, rfl⟩ := hmem 0 z hz
      exact ⟨by rw [← hτ]; exact h0 t ht, 2 * t + 0, by omega, rfl⟩
    · obtain ⟨t, ht, rfl⟩ := hmem 1 z hz
      exact ⟨by rw [← hτ]; exact h1 t ht, 2 * t + 1, by omega, rfl⟩
  · refine ⟨_, _, hcard 1 (by omega), hcard 0 (by omega), fun z hz => ?_, fun z hz => ?_⟩
    · obtain ⟨t, ht, rfl⟩ := hmem 1 z hz
      exact ⟨bool_eq_of_ne_ne (h1 t ht) (Ne.symm hτ), 2 * t + 1, by omega, rfl⟩
    · obtain ⟨t, ht, rfl⟩ := hmem 0 z hz
      exact ⟨by rw [show c (R (2 * t + 0)) = c (R 0) from h0 t ht]; exact hτ, 2 * t + 0,
        by omega, rfl⟩

/-! ### The witness paths of cases (1), (2a), (2b) -/

section Witness

variable {F : SimpleGraph V} {c : V → Bool}

/-- Cases (1) and (3) of Theorem D. `uv` is an edge of `F` inside one side; `y ≠ y'` are on the other
side. The path is `y, u, v, β₁, α₁, …, β_{m-1}, α_{m-1}, y'`. -/
theorem hasKPath_opp (hfull : ∀ p q, c p ≠ c q → F.Adj p q) {m : ℕ} (hm : 1 ≤ m) {u v : V}
    (huv : F.Adj u v) (hcuv : c u = c v) {SA SB : Finset V} (hSA : m + 1 ≤ SA.card)
    (hSAc : ∀ z ∈ SA, c z = c u) (hSB : m + 1 ≤ SB.card) (hSBc : ∀ z ∈ SB, c z ≠ c u)
    {y y' : V} (hy : c y ≠ c u) (hy' : c y' ≠ c u) (hne : y ≠ y') :
    HasKPath F (2 * m + 2) y y' := by
  classical
  obtain ⟨as, has, hasl, hasm⟩ := exists_list_avoid SA [u, v] (m - 1) (by simp; omega)
  obtain ⟨bs, hbs, hbsl, hbsm⟩ := exists_list_avoid SB [y, y'] (m - 1) (by simp; omega)
  have hca : ∀ a ∈ as, c a = c u := fun a ha => hSAc a (hasm a ha).1
  have hcb : ∀ b ∈ bs, c b ≠ c u := fun b hb => hSBc b (hbsm b hb).1
  have hav : ∀ a ∈ as, a ≠ u ∧ a ≠ v := fun a ha => by simpa using (hasm a ha).2
  have hbv : ∀ b ∈ bs, b ≠ y ∧ b ≠ y' := fun b hb => by simpa using (hbsm b hb).2
  have hT : (v :: (alt bs as ++ [y'])).Nodup := by
    refine nodup_tail hbs has (by simp) (fun z hz hza => hcb z hz (hca z hza))
      (fun z hz h => (hbv z hz).2 (by simpa using h))
      (fun z hz h => hy' (by rw [← (show z = y' by simpa using h)]; exact hca z hz))
      (fun h => hcb v h hcuv.symm) (fun h => (hav v h).2 rfl)
      (fun h => hy' (by rw [← (show v = y' by simpa using h)]; exact hcuv.symm))
  refine hasKPath_of_list (l := u :: v :: (alt bs as ++ [y'])) ?_ ?_ ?_ ?_
  · rw [List.isChain_cons_cons, List.isChain_cons_cons]
    refine ⟨hfull _ _ hy, huv, ?_⟩
    refine isChain_alt c hfull bs as v [y'] (fun b hb => by rw [← hcuv]; exact hcb b hb)
      (fun a ha => by rw [← hcuv]; exact hca a ha) (fun q hq => ?_)
    rw [List.isChain_cons_cons]
    exact ⟨hfull _ _ (by rw [hq, ← hcuv]; exact Ne.symm hy'), List.isChain_singleton _⟩
  · refine List.nodup_cons.mpr ⟨fun h => ?_, List.nodup_cons.mpr ⟨fun h => ?_, hT⟩⟩
    · rcases List.mem_cons.mp h with h | h
      · exact hy (by rw [h])
      · rcases mem_tail h with h | h | h | h
        · exact hy (by rw [h, hcuv])
        · exact (hbv y h).1 rfl
        · exact hy (hca y h)
        · exact hne (by simpa using h)
    · rcases mem_tail h with h | h | h | h
      · exact F.ne_of_adj huv h
      · exact hcb u h rfl
      · exact (hav u h).1 rfl
      · exact hy' (by rw [← (show u = y' by simpa using h)])
  · exact getLast?_cons_append_append (u :: v :: alt bs as) [] y y'
  · simp only [List.length_cons, List.length_append, List.length_nil,
      length_alt bs as (by omega), hbsl]
    omega

/-- Case (2a) of Theorem D. `uv` is an edge of `F` inside one side, which has at least `m + 2`
vertices; `x ≠ x'` are on that side and different from `u`, `v`. The path is
`x, β₁, u, v, β₂, α₂, …, α_{m-1}, β_m, x'`. -/
theorem hasKPath_same_far (hfull : ∀ p q, c p ≠ c q → F.Adj p q) {m : ℕ} (hm : 2 ≤ m) {u v : V}
    (huv : F.Adj u v) (hcuv : c u = c v) {SA SB : Finset V} (hSA : m + 2 ≤ SA.card)
    (hSAc : ∀ z ∈ SA, c z = c u) (hSB : m + 1 ≤ SB.card) (hSBc : ∀ z ∈ SB, c z ≠ c u)
    {x x' : V} (hx : c x = c u) (hx' : c x' = c u) (hne : x ≠ x') (hxu : x ≠ u) (hxv : x ≠ v)
    (hx'u : x' ≠ u) (hx'v : x' ≠ v) : HasKPath F (2 * m + 2) x x' := by
  classical
  obtain ⟨as, has, hasl, hasm⟩ := exists_list_avoid SA [x, x', u, v] (m - 2) (by simp; omega)
  obtain ⟨bs0, hbs0, hbsl0, hbsm0⟩ := exists_list_avoid SB [] m (by simp; omega)
  obtain ⟨b1, b2, bs, rfl⟩ : ∃ b1 b2 bs, bs0 = b1 :: b2 :: bs := by
    match bs0, hbsl0 with
    | b1 :: b2 :: bs, _ => exact ⟨b1, b2, bs, rfl⟩
    | [_], h => simp at h; omega
    | [], h => simp at h; omega
  have hbsl : bs.length = m - 2 := by simp at hbsl0; omega
  rw [List.nodup_cons, List.nodup_cons, List.mem_cons] at hbs0
  obtain ⟨hb1, hb2, hbs⟩ := hbs0
  have hca : ∀ a ∈ as, c a = c u := fun a ha => hSAc a (hasm a ha).1
  have hcb0 : ∀ b ∈ b1 :: b2 :: bs, c b ≠ c u := fun b hb => hSBc b (hbsm0 b hb).1
  have hcb1 : c b1 ≠ c u := hcb0 b1 (by simp)
  have hcb2 : c b2 ≠ c u := hcb0 b2 (by simp)
  have hcb : ∀ b ∈ bs, c b ≠ c u := fun b hb => hcb0 b (by simp [hb])
  have hav : ∀ a ∈ as, a ≠ x ∧ a ≠ x' ∧ a ≠ u ∧ a ≠ v := fun a ha => by
    simpa using (hasm a ha).2
  have hsuf : ∀ z, z ∈ [b2, x'] → z = b2 ∨ z = x' := fun z hz => by simpa using hz
  have hT : (v :: (alt bs as ++ [b2, x'])).Nodup := by
    refine nodup_tail hbs has ?_ (fun z hz hza => hcb z hz (hca z hza)) (fun z hz h => ?_)
      (fun z hz h => ?_) (fun h => hcb v h hcuv.symm) (fun h => (hav v h).2.2.2 rfl) (fun h => ?_)
    · rw [List.nodup_cons]
      exact ⟨fun h => hcb2 (by rw [show b2 = x' by simpa using h]; exact hx'), by simp⟩
    · rcases hsuf z h with h | h
      · exact hb2 (h ▸ hz)
      · exact hcb z hz (by rw [h]; exact hx')
    · rcases hsuf z h with h | h
      · exact hcb2 (by rw [← h]; exact hca z hz)
      · exact (hav z hz).2.1 h
    · rcases hsuf v h with h | h
      · exact hcb2 (by rw [← h]; exact hcuv.symm)
      · exact hx'v h.symm
  refine hasKPath_of_list (l := b1 :: u :: v :: (alt bs as ++ [b2, x'])) ?_ ?_ ?_ ?_
  · rw [List.isChain_cons_cons, List.isChain_cons_cons, List.isChain_cons_cons]
    refine ⟨hfull _ _ (by rw [hx]; exact Ne.symm hcb1), hfull _ _ hcb1, huv, ?_⟩
    refine isChain_alt c hfull bs as v [b2, x'] (fun b hb => by rw [← hcuv]; exact hcb b hb)
      (fun a ha => by rw [← hcuv]; exact hca a ha) (fun q hq => ?_)
    rw [List.isChain_cons_cons, List.isChain_cons_cons]
    exact ⟨hfull _ _ (by rw [hq, ← hcuv]; exact Ne.symm hcb2),
      hfull _ _ (by rw [hx']; exact hcb2), List.isChain_singleton _⟩
  · refine List.nodup_cons.mpr ⟨fun h => ?_, List.nodup_cons.mpr ⟨fun h => ?_,
      List.nodup_cons.mpr ⟨fun h => ?_, hT⟩⟩⟩
    · rcases List.mem_cons.mp h with h | h
      · exact hcb1 (by rw [← h]; exact hx)
      · rcases List.mem_cons.mp h with h | h
        · exact hxu h
        · rcases mem_tail h with h | h | h | h
          · exact hxv h
          · exact hcb x h hx
          · exact (hav x h).1 rfl
          · rcases hsuf x h with h | h
            · exact hcb2 (by rw [← h]; exact hx)
            · exact hne h
    · rcases List.mem_cons.mp h with h | h
      · exact hcb1 (by rw [h])
      · rcases mem_tail h with h | h | h | h
        · exact hcb1 (by rw [h, hcuv])
        · exact hb1 (Or.inr h)
        · exact hcb1 (hca b1 h)
        · rcases hsuf b1 h with h | h
          · exact hb1 (Or.inl h)
          · exact hcb1 (by rw [h]; exact hx')
    · rcases mem_tail h with h | h | h | h
      · exact F.ne_of_adj huv h
      · exact hcb u h rfl
      · exact (hav u h).2.2.1 rfl
      · rcases hsuf u h with h | h
        · exact hcb2 (by rw [← h])
        · exact hx'u h.symm
  · exact getLast?_cons_append_append (b1 :: u :: v :: alt bs as) [b2] x x'
  · simp only [List.length_cons, List.length_append, List.length_nil,
      length_alt bs as (by omega), hbsl]
    omega

/-- Case (2b) of Theorem D. `uv` is an edge of `F` inside one side, which has at least `m + 2`
vertices; `x'` is on that side and different from `u`, `v`. The path is
`u, v, β₁, α₁, …, β_{m-1}, α_{m-1}, β_m, x'`. -/
theorem hasKPath_same_near (hfull : ∀ p q, c p ≠ c q → F.Adj p q) {m : ℕ} (hm : 1 ≤ m) {u v : V}
    (huv : F.Adj u v) (hcuv : c u = c v) {SA SB : Finset V} (hSA : m + 2 ≤ SA.card)
    (hSAc : ∀ z ∈ SA, c z = c u) (hSB : m + 1 ≤ SB.card) (hSBc : ∀ z ∈ SB, c z ≠ c u)
    {x' : V} (hx' : c x' = c u) (hx'u : x' ≠ u) (hx'v : x' ≠ v) :
    HasKPath F (2 * m + 2) u x' := by
  classical
  obtain ⟨as, has, hasl, hasm⟩ := exists_list_avoid SA [u, v, x'] (m - 1) (by simp; omega)
  obtain ⟨bs0, hbs0, hbsl0, hbsm0⟩ := exists_list_avoid SB [] m (by simp; omega)
  obtain ⟨b2, bs, rfl⟩ : ∃ b2 bs, bs0 = b2 :: bs := by
    match bs0, hbsl0 with
    | b2 :: bs, _ => exact ⟨b2, bs, rfl⟩
    | [], h => simp at h; omega
  have hbsl : bs.length = m - 1 := by simp at hbsl0; omega
  rw [List.nodup_cons] at hbs0
  obtain ⟨hb2, hbs⟩ := hbs0
  have hca : ∀ a ∈ as, c a = c u := fun a ha => hSAc a (hasm a ha).1
  have hcb0 : ∀ b ∈ b2 :: bs, c b ≠ c u := fun b hb => hSBc b (hbsm0 b hb).1
  have hcb2 : c b2 ≠ c u := hcb0 b2 (by simp)
  have hcb : ∀ b ∈ bs, c b ≠ c u := fun b hb => hcb0 b (by simp [hb])
  have hav : ∀ a ∈ as, a ≠ u ∧ a ≠ v ∧ a ≠ x' := fun a ha => by simpa using (hasm a ha).2
  have hsuf : ∀ z, z ∈ [b2, x'] → z = b2 ∨ z = x' := fun z hz => by simpa using hz
  have hT : (v :: (alt bs as ++ [b2, x'])).Nodup := by
    refine nodup_tail hbs has ?_ (fun z hz hza => hcb z hz (hca z hza)) (fun z hz h => ?_)
      (fun z hz h => ?_) (fun h => hcb v h hcuv.symm) (fun h => (hav v h).2.1 rfl) (fun h => ?_)
    · rw [List.nodup_cons]
      exact ⟨fun h => hcb2 (by rw [show b2 = x' by simpa using h]; exact hx'), by simp⟩
    · rcases hsuf z h with h | h
      · exact hb2 (h ▸ hz)
      · exact hcb z hz (by rw [h]; exact hx')
    · rcases hsuf z h with h | h
      · exact hcb2 (by rw [← h]; exact hca z hz)
      · exact (hav z hz).2.2 h
    · rcases hsuf v h with h | h
      · exact hcb2 (by rw [← h]; exact hcuv.symm)
      · exact hx'v h.symm
  refine hasKPath_of_list (l := v :: (alt bs as ++ [b2, x'])) ?_ ?_ ?_ ?_
  · rw [List.isChain_cons_cons]
    refine ⟨huv, ?_⟩
    refine isChain_alt c hfull bs as v [b2, x'] (fun b hb => by rw [← hcuv]; exact hcb b hb)
      (fun a ha => by rw [← hcuv]; exact hca a ha) (fun q hq => ?_)
    rw [List.isChain_cons_cons, List.isChain_cons_cons]
    exact ⟨hfull _ _ (by rw [hq, ← hcuv]; exact Ne.symm hcb2),
      hfull _ _ (by rw [hx']; exact hcb2), List.isChain_singleton _⟩
  · refine List.nodup_cons.mpr ⟨fun h => ?_, hT⟩
    rcases mem_tail h with h | h | h | h
    · exact F.ne_of_adj huv h
    · exact hcb u h rfl
    · exact (hav u h).1 rfl
    · rcases hsuf u h with h | h
      · exact hcb2 (by rw [← h])
      · exact hx'u h.symm
  · exact getLast?_cons_append_append (v :: alt bs as) [b2] u x'
  · simp only [List.length_cons, List.length_append, List.length_nil,
      length_alt bs as (by omega), hbsl]
    omega

end Witness

/-! ### Case (3): the Hamiltonian path of "k-cycle plus a chord" -/

/-- The vertex sequence `c_{i+1}, …, c_j, c_i, c_{i-1}, …, c_0, c_{k-1}, …, c_{j+1}`. -/
def hamFn (R : ℕ → V) (k i j : ℕ) (t : ℕ) : V :=
  if t < j - i then R (i + 1 + t)
  else if t - (j - i) ≤ i then R (i - (t - (j - i)))
  else R (k + i - (t - (j - i)))

/-- If the ends `R i`, `R j` (`i < j`) of an edge of `H` lie on an alternating `k`-path `R` of `H`
and have the same colour, then after two rounds there is an edge inside the other colour class. -/
theorem exists_opp_edge_lt {H : SimpleGraph V} {c : V → Bool} {R : ℕ → V} {a b : V} {k : ℕ}
    (hk : 4 ≤ k) (hkev : k % 2 = 0) (hR : IsPathFn H k R a b)
    (hRc : ∀ i, i + 1 < k → c (R i) ≠ c (R (i + 1))) {i j : ℕ} (hij : i < j) (hj : j < k)
    (hadj : H.Adj (R i) (R j)) (hcol : c (R i) = c (R j)) :
    ∃ w w', (proc k H 2).Adj w w' ∧ c w ≠ c (R i) ∧ c w' ≠ c (R i) := by
  have hpar : i % 2 = j % 2 := (same_color_pathFn hRc (by omega) hj).mp hcol
  have h1 : proc k H 1 = step k H := proc_succ k H 0
  have hHH1 : H ≤ proc k H 1 := le_proc k H 1
  have hclose : (proc k H 1).Adj (R 0) (R (k - 1)) := by
    rw [h1]
    refine Or.inr ⟨fun e => ?_, IsPathFn.hasKPath ⟨hR.pos, rfl, rfl, hR.adj, hR.inj⟩⟩
    have := hR.inj _ _ (by omega) (by omega) e
    omega
  have hfw : ∀ p q, q = p + 1 → q < k → (proc k H 1).Adj (R p) (R q) := by
    rintro p q rfl hq
    exact hHH1 (hR.adj p hq)
  have hbw : ∀ p q, p = q + 1 → p < k → (proc k H 1).Adj (R p) (R q) := by
    rintro p q rfl hp
    exact (hHH1 (hR.adj q hp)).symm
  have hch : ∀ p q, p = j → q = i → (proc k H 1).Adj (R p) (R q) := by
    rintro p q rfl rfl
    exact (hHH1 hadj).symm
  have hcl : ∀ p q, p = 0 → q = k - 1 → (proc k H 1).Adj (R p) (R q) := by
    rintro p q rfl rfl
    exact hclose
  have hinj : ∀ s t, s < k → t < k → hamFn R k i j s = hamFn R k i j t → s = t := by
    intro s t hs ht e
    unfold hamFn at e
    split_ifs at e <;>
      (have := hR.inj _ _ (by omega) (by omega) e; omega)
  have hpath : IsPathFn (proc k H 1) k (hamFn R k i j) (R (i + 1)) (hamFn R k i j (k - 1)) := by
    refine ⟨by omega, ?_, rfl, ?_, hinj⟩
    · unfold hamFn
      rw [if_pos (by omega)]
    · intro t ht
      unfold hamFn
      split_ifs <;>
        first
          | exact hfw _ _ (by omega) (by omega)
          | exact hbw _ _ (by omega) (by omega)
          | exact hch _ _ (by omega) (by omega)
          | exact hcl _ _ (by omega) (by omega)
  refine ⟨R (i + 1), hamFn R k i j (k - 1), ?_, (hRc i (by omega)).symm, ?_⟩
  · rw [show (2 : ℕ) = 1 + 1 from rfl, proc_succ]
    refine Or.inr ⟨fun e => ?_, hpath.hasKPath⟩
    have h0 : hamFn R k i j 0 = R (i + 1) := hpath.start
    have := hinj 0 (k - 1) (by omega) (by omega) (h0.trans e)
    omega
  · unfold hamFn
    split_ifs <;>
      first
        | (exfalso; omega)
        | (intro e
           have := (same_color_pathFn hRc (by omega) (by omega)).mp e
           omega)

/-- The same without the assumption `i < j`. -/
theorem exists_opp_edge {H : SimpleGraph V} {c : V → Bool} {R : ℕ → V} {a b : V} {k : ℕ}
    (hk : 4 ≤ k) (hkev : k % 2 = 0) (hR : IsPathFn H k R a b)
    (hRc : ∀ i, i + 1 < k → c (R i) ≠ c (R (i + 1))) {u v : V} (huv : H.Adj u v)
    (hcuv : c u = c v) {i j : ℕ} (hi : i < k) (hj : j < k) (hRi : R i = u) (hRj : R j = v) :
    ∃ w w', (proc k H 2).Adj w w' ∧ c w ≠ c u ∧ c w' ≠ c u := by
  subst hRi hRj
  rcases lt_trichotomy i j with h | h | h
  · exact exists_opp_edge_lt hk hkev hR hRc h hj huv hcuv
  · exact absurd (h ▸ rfl) (H.ne_of_adj huv)
  · obtain ⟨w, w', hww, hw, hw'⟩ := exists_opp_edge_lt hk hkev hR hRc h hi huv.symm hcuv.symm
    exact ⟨w, w', hww, by rw [hcuv]; exact hw, by rw [hcuv]; exact hw'⟩

/-! ### Theorem D -/

/-- **Theorem D** (CT-EVEN, FINDINGS R3.1). Let `k ≥ 6` be even, `H` a graph, and `c` a colouring
of its vertices by two colours such that a `k`-path `R` of `H` alternates between the colours and
an edge `uv` of `H` has both ends of the same colour. If `ρ ≥ 2` and every two vertices of different
colours are adjacent in `H_ρ`, then `H_{ρ+1}` is the complete graph. -/
theorem proc_succ_eq_top_of_sides {k : ℕ} (hk : 6 ≤ k) (heven : Even k) {H : SimpleGraph V}
    (c : V → Bool) {R : ℕ → V} {a b : V} (hR : IsPathFn H k R a b)
    (hRc : ∀ i, i + 1 < k → c (R i) ≠ c (R (i + 1))) {u v : V} (huv : H.Adj u v)
    (hcuv : c u = c v) {ρ : ℕ} (hρ : 2 ≤ ρ)
    (hfull : ∀ p q, c p ≠ c q → (proc k H ρ).Adj p q) : proc k H (ρ + 1) = ⊤ := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m + 2 := by
    obtain ⟨t, ht⟩ := heven
    exact ⟨t - 1, by omega⟩
  have hm : 2 ≤ m := by omega
  have hHF : H ≤ proc (2 * m + 2) H ρ := le_proc _ H ρ
  have huvF : (proc (2 * m + 2) H ρ).Adj u v := hHF huv
  obtain ⟨SA, SB, hSA, hSB, hSAc, hSBc⟩ := exists_sides hR hRc (c u)
  have hSAc' : ∀ z ∈ SA, c z = c u := fun z hz => (hSAc z hz).1
  have hSBc' : ∀ z ∈ SB, c z ≠ c u := fun z hz => (hSBc z hz).1
  -- pairs on the side of `u`, case (2): one of `u`, `v` is not on `R`
  have case2 : ∀ z, c z = c u → (∀ i, i < 2 * m + 2 → R i ≠ z) → ∀ p q, p ≠ q → c p = c u →
      c q = c u → (proc (2 * m + 2) H (ρ + 1)).Adj p q := by
    intro z hz hzR
    have hzSA : z ∉ SA := fun h => by
      obtain ⟨-, i, hi, hiz⟩ := hSAc z h
      exact hzR i hi hiz
    have hSA' : m + 2 ≤ (insert z SA).card := by
      rw [Finset.card_insert_of_notMem hzSA]
      omega
    have hSA'c : ∀ y ∈ insert z SA, c y = c u := fun y hy => by
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hz
      · exact hSAc' y hy
    have hSA'cv : ∀ y ∈ insert z SA, c y = c v := fun y hy => by rw [← hcuv]; exact hSA'c y hy
    have hSBcv : ∀ y ∈ SB, c y ≠ c v := fun y hy => by rw [← hcuv]; exact hSBc' y hy
    -- from `u` and from `v` to any other vertex of the side
    have nearU : ∀ q, c q = c u → q ≠ u → q ≠ v → (proc (2 * m + 2) H (ρ + 1)).Adj u q :=
      fun q hq hqu hqv => adj_succ_of_hasKPath
        (hasKPath_same_near hfull (by omega) huvF hcuv hSA' hSA'c (by omega) hSBc' hq hqu hqv)
        (Ne.symm hqu)
    have nearV : ∀ q, c q = c u → q ≠ u → q ≠ v → (proc (2 * m + 2) H (ρ + 1)).Adj v q :=
      fun q hq hqu hqv => adj_succ_of_hasKPath
        (hasKPath_same_near hfull (by omega) huvF.symm hcuv.symm hSA' hSA'cv (by omega) hSBcv
          (by rw [← hcuv]; exact hq) hqv hqu)
        (Ne.symm hqv)
    intro p q hpq hp hq
    have huvS : (proc (2 * m + 2) H (ρ + 1)).Adj u v :=
      proc_mono _ H (Nat.le_succ ρ) huvF
    by_cases hpu : p = u
    · subst hpu
      by_cases hqv : q = v
      · subst hqv
        exact huvS
      · exact nearU q hq (Ne.symm hpq) hqv
    by_cases hpv : p = v
    · subst hpv
      by_cases hqu : q = u
      · subst hqu
        exact huvS.symm
      · exact nearV q hq hqu (Ne.symm hpq)
    by_cases hqu : q = u
    · subst hqu
      exact (nearU p hp hpu hpv).symm
    by_cases hqv : q = v
    · subst hqv
      exact (nearV p hp hpu hpv).symm
    exact adj_succ_of_hasKPath
      (hasKPath_same_far hfull hm huvF hcuv hSA' hSA'c (by omega) hSBc' hp hq hpq hpu hpv hqu hqv)
      hpq
  have key : ∀ p q, p ≠ q → (proc (2 * m + 2) H (ρ + 1)).Adj p q := by
    intro p q hpq
    by_cases hc : c p = c q
    · by_cases hpu : c p = c u
      · have hqu : c q = c u := hc ▸ hpu
        by_cases hu : ∃ i, i < 2 * m + 2 ∧ R i = u
        · by_cases hv : ∃ j, j < 2 * m + 2 ∧ R j = v
          · -- case (3): `u` and `v` are both on `R`
            obtain ⟨i, hi, hRi⟩ := hu
            obtain ⟨j, hj, hRj⟩ := hv
            obtain ⟨w, w', hww, hw, hw'⟩ :=
              exists_opp_edge (by omega) (by omega) hR hRc huv hcuv hi hj hRi hRj
            have hwwF : (proc (2 * m + 2) H ρ).Adj w w' := proc_mono _ H hρ hww
            have hcww : c w = c w' := bool_eq_of_ne_ne hw hw'
            refine adj_succ_of_hasKPath (hasKPath_opp hfull (by omega) hwwF hcww
              (SA := SB) (SB := SA) (by omega) (fun z hz => bool_eq_of_ne_ne (hSBc' z hz) hw)
              (by omega) (fun z hz => by rw [hSAc' z hz]; exact Ne.symm hw)
              (by rw [hpu]; exact Ne.symm hw) (by rw [hqu]; exact Ne.symm hw) hpq) hpq
          · exact case2 v hcuv.symm (fun i hi h => hv ⟨i, hi, h⟩) p q hpq hpu hqu
        · exact case2 u rfl (fun i hi h => hu ⟨i, hi, h⟩) p q hpq hpu hqu
      · -- case (1): both on the side opposite to `u`
        exact adj_succ_of_hasKPath (hasKPath_opp hfull (by omega) huvF hcuv (by omega) hSAc'
          (by omega) hSBc' hpu (by rw [← hc]; exact hpu) hpq) hpq
    · exact proc_mono _ H (Nat.le_succ ρ) (hfull p q hc)
  ext p q
  rw [top_adj]
  exact ⟨fun h => (proc (2 * m + 2) H (ρ + 1)).ne_of_adj h, key p q⟩

end Cycbp
