/-
# Q-RM-K.3 — proof of the Through Lemma

Written proof: `RM-K/FINDINGS.md#R1.4` (Suppression, Lemma ABS, Lemma JUMP, Through Lemma,
Corollary T1's setting). Input: Lemma R = NGT-D25 = `RhoMin.reach` (RhoMinLean, imported as a
theorem, transported to lists in `RhoMinK.Support.ReachL`).

Route.
* A common interval `D` of all paths is, for each colour `c`, the list `L c` of its vertices in the
  order of `H c` (a contiguous stretch of positions); consecutive elements of `L c` are edges of
  colour `c`, and the ports of colour `c` are the two ends of `L c` (`exists_list`).
* `core` is ABS and JUMP at once. Colours `π` (in at `x`), `ν`, `γ` pairwise different; the target
  `z` is an end of `L π` (ABS, `j = π`) or of `L ν` (JUMP, `j = ν`). If `x –γ– z` take it. Otherwise
  take a `γ`-neighbour `w` of `z`, delete `z` from `L π` and `L ν` (suppression), and apply Lemma R
  from `x` (head of `L π`) to `w`, first step in `ν`. Walking along the path R (`prefix_split`):
  if every step is a genuine edge, R then `w –γ– z`; at the first shortcut `s s'` around `z`
  (in colour `π` or `ν`, never `j`, since `z` is an end of `L j`) stop at `s` and take the genuine
  edge `s – z` of the shortcut's colour.
* Colour choice for `k ≥ 3`, `p = q` (single vertex), and the extension by `α –i– p`, `q –j– β`.

The written proof's case (b) of ABS distinguishes `s = x` (then `xy` is an edge of colour 2); here
that case is the prefix `[x]` of `prefix_split`, no separate argument.
-/
import RhoMinK.Rows.Q_RM_K_3.Stmt
import RhoMinK.Support.ReachL

namespace RhoMinK

variable {k n : ℕ}

/-! ## Properly coloured paths: appending an edge -/

/-- Appending an edge `s –d– z` to a path ending at `s` whose last colour may be followed by `d`. -/
theorem kcross_snoc (H : Fin k → Equiv.Perm (Fin n)) {s z : Fin n} {d : Fin k}
    {q : Option (Fin k)} (hadj : KAdj H d s z) (hq : q ≠ some d) :
    ∀ (r : List (Fin n)) (p : Option (Fin k)), KCross H p (r ++ [s]) (some d) →
      KCross H p (r ++ [s, z]) q := by
  intro r
  induction r with
  | nil =>
    intro p h
    refine ⟨d, fun he => h d he rfl, hadj, ?_⟩
    intro c hc
    cases Option.some_inj.1 hc
    exact hq
  | cons a r ih =>
    intro p h
    rcases r with _ | ⟨b, r⟩
    · obtain ⟨c, h1, h2, h3⟩ := h
      exact ⟨c, h1, h2, ih _ h3⟩
    · obtain ⟨c, h1, h2, h3⟩ := h
      exact ⟨c, h1, h2, ih _ h3⟩

/-- With no edge after it, a crossing path is a `KAlt` path. -/
theorem kalt_of_kcross (H : Fin k → Equiv.Perm (Fin n)) :
    ∀ (l : List (Fin n)) (p : Option (Fin k)), KCross H p l none → KAlt H p l
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | _ :: v :: l, _, ⟨c, h1, h2, h3⟩ => ⟨c, h1, h2, kalt_of_kcross H (v :: l) _ h3⟩

theorem exists_cons_of_prefix {α : Type*} {l : List α} {s v : α} {r : List α}
    (h : l ++ [s] <+: v :: r) : ∃ t, l ++ [s] = v :: t := by
  obtain ⟨w, hw⟩ := h
  rcases hrs : l ++ [s] with _ | ⟨a, t⟩
  · simp at hrs
  · rw [hrs] at hw
    simp only [List.cons_append, List.cons.injEq] at hw
    exact ⟨t, by rw [hw.1]⟩

/-! ## The prefix argument -/

/-- Walk along an alternating path of the suppressed instance (`P`, `V` with colours `colB false`,
`colB true`). Either every step is a genuine edge, and the path is properly coloured up to an exit
by colour `γ`; or at the first shortcut (first-met end `s`) the prefix up to `s` is properly
coloured and `s – z` is an edge of the shortcut's colour `d ≠ j`. -/
theorem prefix_split (H : Fin k → Equiv.Perm (Fin n)) (P V : List (Fin n)) (colB : Bool → Fin k)
    (γ j : Fin k) (z : Fin n) (hcol : colB false ≠ colB true) (hγ : ∀ b, colB b ≠ γ)
    (hF : ∀ b u v, (if b then LAdj V u v else LAdj P u v) →
      KAdj H (colB b) u v ∨ (KAdj H (colB b) u z ∧ colB b ≠ j)) :
    ∀ (r : List (Fin n)) (c : Bool) (p : Option (Fin k)) (u : Fin n), AltL P V c (u :: r) →
      p ≠ some (colB c) → p ≠ some γ →
      KCross H p (u :: r) (some γ) ∨
        ∃ (r' : List (Fin n)) (s : Fin n) (d : Fin k), r' ++ [s] <+: u :: r ∧ d ≠ j ∧
          KCross H p (r' ++ [s]) (some d) ∧ KAdj H d s z := by
  intro r
  induction r with
  | nil =>
    intro c p u _ _ hpγ
    left
    intro c' hc' he
    exact hpγ (hc'.trans he.symm)
  | cons v r ih =>
    intro c p u h hp hpγ
    obtain ⟨hadj, hrest⟩ := h
    rcases hF c u v hadj with hg | ⟨hs, hj⟩
    · have hc' : some (colB c) ≠ some (colB (!c)) := by
        cases c <;> simp [hcol, hcol.symm]
      rcases ih (!c) (some (colB c)) v hrest hc' (by simpa using hγ c) with h | ⟨r', s, d, hpre, hd, hk, hsz⟩
      · exact Or.inl ⟨colB c, hp, hg, h⟩
      · right
        obtain ⟨t, ht⟩ := exists_cons_of_prefix hpre
        refine ⟨u :: r', s, d, ?_, hd, ?_, hsz⟩
        · rw [List.cons_append]
          exact (List.prefix_cons_inj u).2 hpre
        · rw [List.cons_append, ht]
          rw [ht] at hk
          exact ⟨colB c, hp, hg, hk⟩
    · right
      refine ⟨[], u, colB c, by simp, hj, ?_, hs⟩
      intro c' hc' he
      exact hp (hc'.trans he.symm)

/-! ## ABS and JUMP on lists (the core) -/

/-- An element with a predecessor and a successor is not an end. -/
theorem not_end_of_inner {α : Type*} {L : List α} (hL : L.Nodup) {a b z : α} (h1 : Succ L a z)
    (h2 : Succ L z b) : ¬ (L.head? = some z ∨ L.getLast? = some z) := by
  rintro (he | he)
  · exact not_succ_head hL he h1
  · exact not_succ_last hL he h2

/-- After suppressing `z`, an edge of `L` (colour `c`) is genuine or a shortcut around `z`; when `z`
is an end of `L` only the first happens. -/
theorem adj_suppress (H : Fin k → Equiv.Perm (Fin n)) {L : List (Fin n)} (hL : L.Nodup) {z : Fin n}
    (hz : z ∈ L) {c j : Fin k} (hE : ∀ u v, LAdj L u v → KAdj H c u v)
    (hend : c = j → (L.head? = some z ∨ L.getLast? = some z)) (u v : Fin n)
    (h : LAdj (L.erase z) u v) : KAdj H c u v ∨ (KAdj H c u z ∧ c ≠ j) := by
  rcases ladj_erase hL hz h with h | h | h
  · exact Or.inl (hE _ _ h)
  · exact Or.inr ⟨hE _ _ (Or.inl h.1), fun hc => not_end_of_inner hL h.1 h.2 (hend hc)⟩
  · exact Or.inr ⟨hE _ _ (Or.inr h.2), fun hc => not_end_of_inner hL h.1 h.2 (hend hc)⟩

/-- **ABS and JUMP** for lists. `x` is the head of `Lπ`; `z ≠ x` is an end of `Lπ` (then `j = π`,
Lemma ABS) or of `Lν` (then `j = ν`, Lemma JUMP); `z` has a `γ`-neighbour. Then a PC path from `x`
to `z` inside the vertex set, first colour not `π`, last colour not `j`. -/
theorem core (H : Fin k → Equiv.Perm (Fin n)) (π ν γ j : Fin k) (hπν : π ≠ ν) (hπγ : π ≠ γ)
    (hνγ : ν ≠ γ) (hγj : γ ≠ j) (Lπ Lν : List (Fin n)) (hπ : Lπ.Nodup) (hν : Lν.Nodup)
    (hperm : Lν.Perm Lπ) (hEπ : ∀ u v, LAdj Lπ u v → KAdj H π u v)
    (hEν : ∀ u v, LAdj Lν u v → KAdj H ν u v) (x z : Fin n) (hx : Lπ.head? = some x)
    (hz : z ∈ Lπ) (hxz : x ≠ z)
    (hj : (j = π ∧ (Lπ.head? = some z ∨ Lπ.getLast? = some z)) ∨
      (j = ν ∧ (Lν.head? = some z ∨ Lν.getLast? = some z)))
    (hγ : ∃ w, w ≠ z ∧ w ∈ Lπ ∧ KAdj H γ w z) :
    ∃ l : List (Fin n), l.Nodup ∧ (∀ v ∈ l, v ∈ Lπ) ∧ l.head? = some x ∧ l.getLast? = some z ∧
      KCross H (some π) l (some j) := by
  have hxL : x ∈ Lπ := List.mem_of_mem_head? hx
  by_cases hxz' : KAdj H γ x z
  · refine ⟨[x, z], by simp [hxz], ?_, rfl, rfl, γ, by simpa using hπγ, hxz', ?_⟩
    · intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact hxL
      · exact hz
    · intro c hc he
      exact hγj ((Option.some_inj.1 hc).trans (Option.some_inj.1 he).symm)
  obtain ⟨w, hwz, hwL, hwγ⟩ := hγ
  have hwx : w ≠ x := by rintro rfl; exact hxz' hwγ
  have hzν : z ∈ Lν := hperm.mem_iff.2 hz
  have hP : (Lπ.erase z).Nodup := hπ.erase z
  have hV : (Lν.erase z).Perm (Lπ.erase z) := hperm.erase z
  have hxP : (Lπ.erase z).head? = some x := by
    obtain ⟨ys, rfl⟩ := List.head?_eq_some_iff.1 hx
    rw [List.erase_cons_tail (by simpa using hxz)]
    rfl
  have hwP : w ∈ Lπ.erase z := (hπ.mem_erase_iff).2 ⟨hwz, hwL⟩
  obtain ⟨R, hRnd, hRmem, hRh, hRl, hRalt⟩ := reachL _ _ hP hV x w hxP hwP hwx
  have hzR : z ∉ R := fun h => hπ.not_mem_erase (hRmem z h)
  have hRL : ∀ v ∈ R, v ∈ Lπ := fun v hv => List.mem_of_mem_erase (hRmem v hv)
  obtain ⟨R0, rfl⟩ := List.head?_eq_some_iff.1 hRh
  let colB : Bool → Fin k := fun b => if b then ν else π
  have hF : ∀ b u v, (if b then LAdj (Lν.erase z) u v else LAdj (Lπ.erase z) u v) →
      KAdj H (colB b) u v ∨ (KAdj H (colB b) u z ∧ colB b ≠ j) := by
    intro b u v h
    cases b
    · simp only [Bool.false_eq_true, if_false] at h
      refine adj_suppress H hπ hz hEπ ?_ u v h
      intro hc
      rcases hj with ⟨-, he⟩ | ⟨hjν, -⟩
      · exact he
      · exact absurd (hc.trans hjν) hπν
    · simp only [if_true] at h
      refine adj_suppress H hν hzν hEν ?_ u v h
      intro hc
      rcases hj with ⟨hjπ, -⟩ | ⟨-, he⟩
      · exact absurd (hc.trans hjπ) hπν.symm
      · exact he
  have hcol : colB false ≠ colB true := by simpa [colB] using hπν
  have hγ' : ∀ b, colB b ≠ γ := by intro b; cases b <;> simp [colB, hπγ, hνγ]
  rcases prefix_split H _ _ colB γ j z hcol hγ' hF R0 true (some π) x hRalt
      (by simpa [colB] using hπν) (by simpa using hπγ) with hA | ⟨r', s, d, hpre, hdj, hk, hsz⟩
  · obtain ⟨R1, hR1⟩ := List.getLast?_eq_some_iff.1 hRl
    have e : x :: R0 ++ [z] = R1 ++ [w, z] := by rw [hR1]; simp
    refine ⟨x :: R0 ++ [z], ?_, ?_, by simp, List.getLast?_concat, ?_⟩
    · rw [List.nodup_append]
      exact ⟨hRnd, by simp, fun a ha b hb => by
        simp only [List.mem_singleton] at hb; subst hb; rintro rfl; exact hzR ha⟩
    · intro v hv
      rcases List.mem_append.1 hv with hv | hv
      · exact hRL v hv
      · simp only [List.mem_singleton] at hv; subst hv; exact hz
    · rw [e]
      rw [hR1] at hA
      exact kcross_snoc H hwγ (by simpa using hγj.symm) R1 _ hA
  · obtain ⟨t, ht⟩ := exists_cons_of_prefix hpre
    have hsub : List.Sublist (r' ++ [s]) (x :: R0) := hpre.sublist
    refine ⟨r' ++ [s, z], ?_, ?_, ?_, by simp, kcross_snoc H hsz (by simpa using hdj.symm) r' _ hk⟩
    · have e : r' ++ [s, z] = (r' ++ [s]) ++ [z] := by simp
      rw [e, List.nodup_append]
      exact ⟨hRnd.sublist hsub, by simp, fun a ha b hb => by
        simp only [List.mem_singleton] at hb; subst hb; rintro rfl; exact hzR (hsub.subset ha)⟩
    · intro v hv
      have e : r' ++ [s, z] = (r' ++ [s]) ++ [z] := by simp
      rw [e] at hv
      rcases List.mem_append.1 hv with hv | hv
      · exact hRL v (hsub.subset hv)
      · simp only [List.mem_singleton] at hv; subst hv; exact hz
    · have e : r' ++ [s, z] = (r' ++ [s]) ++ [z] := by simp
      rw [e, ht]
      rfl

/-! ## A common interval as a list, for each colour -/

/-- The vertices of a common interval `D`, in the order of `H c`: a duplicate-free list with the
elements of `D`, whose consecutive elements are edges of colour `c`, and whose ends are the ports of
colour `c`. -/
theorem exists_list (H : Fin k → Equiv.Perm (Fin n)) (D : Finset (Fin n)) (hD : D.Nonempty)
    (hI : IsInterval H D) (c : Fin k) :
    ∃ L : List (Fin n), L.Nodup ∧ (∀ v, v ∈ L ↔ v ∈ D) ∧ (∀ u v, LAdj L u v → KAdj H c u v) ∧
      ∀ p, IsPort H D c p → L.head? = some p ∨ L.getLast? = some p := by
  obtain ⟨a, ha, hamin⟩ := D.exists_min_image (fun v => H c v) hD
  obtain ⟨b, hb, hbmax⟩ := D.exists_max_image (fun v => H c v) hD
  have hab : (H c a).val ≤ (H c b).val := hamin b hb
  have hbn : (H c b).val < n := (H c b).isLt
  let f : Fin ((H c b).val - (H c a).val + 1) → Fin n := fun t =>
    (H c).symm ⟨(H c a).val + t.val, by omega⟩
  have hf : ∀ t, (H c (f t)).val = (H c a).val + t.val := by intro t; simp [f]
  refine ⟨List.ofFn f, ?_, ?_, ?_, ?_⟩
  · refine List.nodup_ofFn.2 fun s t h => Fin.ext ?_
    have h1 := hf s
    have h2 := hf t
    rw [h] at h1
    omega
  · intro v
    rw [List.mem_ofFn]
    constructor
    · rintro ⟨t, rfl⟩
      refine hI c a ha b hb _ ?_ ?_
      · rw [Fin.le_def, hf]; omega
      · rw [Fin.le_def, hf]; have := t.isLt; omega
    · intro hv
      have h1 : (H c a).val ≤ (H c v).val := hamin v hv
      have h2 : (H c v).val ≤ (H c b).val := hbmax v hv
      refine ⟨⟨(H c v).val - (H c a).val, by omega⟩, ?_⟩
      apply (H c).injective
      apply Fin.ext
      rw [hf]
      simp only
      omega
  · have key : ∀ u v, Succ (List.ofFn f) u v → KAdj H c u v := by
      intro u v h
      obtain ⟨i, hi, rfl, rfl⟩ := getElem_of_succ h
      left
      simp only [List.getElem_ofFn]
      rw [hf, hf]
      simp only
      omega
    intro u v h
    rcases h with h | h
    · exact key u v h
    · exact (key v u h).symm
  · rintro p ⟨hp, hmin | hmax⟩
    · left
      have he : H c p = H c a := le_antisymm (hmin a ha) (hamin p hp)
      rw [List.ofFn_succ]
      simp only [List.head?_cons, Option.some.injEq]
      apply (H c).injective
      rw [he]
      apply Fin.ext
      rw [hf]
      simp
    · right
      have he : H c p = H c b := le_antisymm (hbmax p hp) (hmax b hb)
      rw [List.ofFn_succ_last, List.getLast?_concat]
      simp only [Option.some.injEq]
      apply (H c).injective
      rw [he]
      apply Fin.ext
      rw [hf]
      simp only [Fin.val_last]
      omega

/-- `exists_list`, oriented so that a given port of colour `c` is the head. -/
theorem exists_list_head (H : Fin k → Equiv.Perm (Fin n)) (D : Finset (Fin n)) (hD : D.Nonempty)
    (hI : IsInterval H D) (c : Fin k) (p : Fin n) (hp : IsPort H D c p) :
    ∃ L : List (Fin n), L.Nodup ∧ (∀ v, v ∈ L ↔ v ∈ D) ∧ (∀ u v, LAdj L u v → KAdj H c u v) ∧
      (∀ q, IsPort H D c q → L.head? = some q ∨ L.getLast? = some q) ∧ L.head? = some p := by
  obtain ⟨L, h1, h2, h3, h4⟩ := exists_list H D hD hI c
  rcases h4 p hp with he | he
  · exact ⟨L, h1, h2, h3, h4, he⟩
  · refine ⟨L.reverse, List.nodup_reverse.2 h1, fun v => by rw [List.mem_reverse]; exact h2 v,
      fun u v h => h3 u v (ladj_reverse h), ?_, ?_⟩
    · intro q hq
      rw [List.head?_reverse, List.getLast?_reverse]
      exact (h4 q hq).symm
    · rwa [List.head?_reverse]

theorem length_eq_card {L : List (Fin n)} {D : Finset (Fin n)} (h1 : L.Nodup)
    (h2 : ∀ v, v ∈ L ↔ v ∈ D) : L.length = D.card := by
  rw [← List.toFinset_card_of_nodup h1]
  congr 1
  ext v
  simp [h2]

/-! ## Colours, ports of the whole set -/

theorem exists_two_ne (hk : 3 ≤ k) (i : Fin k) : ∃ a b : Fin k, a ≠ i ∧ b ≠ i ∧ a ≠ b := by
  obtain ⟨i, hi⟩ := i
  by_cases h0 : i = 0
  · exact ⟨⟨1, by omega⟩, ⟨2, by omega⟩, by simp [Fin.ext_iff]; omega,
      by simp [Fin.ext_iff]; omega, by simp [Fin.ext_iff]⟩
  · by_cases h1 : i = 1
    · exact ⟨⟨0, by omega⟩, ⟨2, by omega⟩, by simp [Fin.ext_iff]; omega,
        by simp [Fin.ext_iff]; omega, by simp [Fin.ext_iff]⟩
    · exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]; omega,
        by simp [Fin.ext_iff]; omega, by simp [Fin.ext_iff]⟩

/-- The colours used by the core: `ν = j` and a third colour `γ` when `i ≠ j`; two further
colours when `i = j`. -/
theorem exists_colours (hk : 3 ≤ k) (i j : Fin k) :
    ∃ ν γ : Fin k, i ≠ ν ∧ i ≠ γ ∧ ν ≠ γ ∧ γ ≠ j ∧ (j = i ∨ j = ν) := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_two_ne hk i
  by_cases hij : i = j
  · subst hij
    exact ⟨a, b, Ne.symm ha, Ne.symm hb, hab, hb, Or.inl rfl⟩
  · by_cases haj : a = j
    · subst haj
      exact ⟨a, b, hij, Ne.symm hb, hab, fun h => hab h.symm, Or.inr rfl⟩
    · exact ⟨j, a, hij, Ne.symm ha, Ne.symm haj, haj, Or.inr rfl⟩

/-! ## The Through Lemma on a common interval, and the extension -/

/-- Any two ports `(p, i)`, `(q, j)` of a common interval `D` (`|D| ≥ 2`, `p ≠ q` or `i ≠ j`) are
joined inside `D` by a PC path whose first edge is not of colour `i` and last edge not of colour
`j`. -/
theorem crossing (H : Fin k → Equiv.Perm (Fin n)) (hk : 3 ≤ k) (D : Finset (Fin n))
    (h2 : 2 ≤ D.card) (hI : IsInterval H D) (p : Fin n) (i : Fin k) (q : Fin n) (j : Fin k)
    (hp : IsPort H D i p) (hq : IsPort H D j q) (hpq : p ≠ q ∨ i ≠ j) :
    ∃ l, CrossPath H D p i q j l := by
  by_cases he : p = q
  · subst he
    have hij : i ≠ j := hpq.resolve_left (not_not.2 rfl)
    refine ⟨[p], by simp, by simpa using hp.1, rfl, rfl, ?_⟩
    intro c hc he
    exact hij ((Option.some_inj.1 hc).trans (Option.some_inj.1 he).symm)
  have hD : D.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨ν, γ, hiν, hiγ, hνγ, hγj, hjc⟩ := exists_colours hk i j
  obtain ⟨Lπ, hπ1, hπ2, hπ3, hπ4, hπ5⟩ := exists_list_head H D hD hI i p hp
  obtain ⟨Lν, hν1, hν2, hν3, hν4⟩ := exists_list H D hD hI ν
  obtain ⟨Lγ, hγ1, hγ2, hγ3, -⟩ := exists_list H D hD hI γ
  have hperm : Lν.Perm Lπ := (List.perm_ext_iff_of_nodup hν1 hπ1).2 (fun v => by rw [hν2, hπ2])
  have hzγ : q ∈ Lγ := (hγ2 q).2 hq.1
  obtain ⟨w, hwq, hwL, hwadj⟩ :=
    exists_ladj hγ1 (by rw [length_eq_card hγ1 hγ2]; exact h2) hzγ
  have hj : (j = i ∧ (Lπ.head? = some q ∨ Lπ.getLast? = some q)) ∨
      (j = ν ∧ (Lν.head? = some q ∨ Lν.getLast? = some q)) := by
    rcases hjc with h | h
    · exact Or.inl ⟨h, hπ4 q (h ▸ hq)⟩
    · exact Or.inr ⟨h, hν4 q (h ▸ hq)⟩
  obtain ⟨l, hl1, hl2, hl3, hl4, hl5⟩ := core H i ν γ j hiν hiγ hνγ hγj Lπ Lν hπ1 hν1 hperm hπ3
    hν3 p q hπ5 ((hπ2 q).2 hq.1) he hj ⟨w, hwq, (hπ2 w).2 ((hγ2 w).1 hwL), hγ3 _ _ hwadj⟩
  exact ⟨l, hl1, fun v hv => (hπ2 v).1 (hl2 v hv), hl3, hl4, hl5⟩

/-- A crossing path, entered by an edge `α –i– p` and left by an edge `q –j– β` (`α ≠ β` outside
`D`), is a PC path. -/
theorem extend (H : Fin k → Equiv.Perm (Fin n)) (D : Finset (Fin n)) (p : Fin n) (i : Fin k)
    (q : Fin n) (j : Fin k) (l : List (Fin n)) (hl : CrossPath H D p i q j l) (α β : Fin n)
    (hα : α ∉ D) (hβ : β ∉ D) (hαβ : α ≠ β) (h1 : KAdj H i α p) (h2 : KAdj H j q β) :
    IsKPC H (α :: l ++ [β]) := by
  obtain ⟨hnd, hmem, hh, hlast, hk⟩ := hl
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 hh
  obtain ⟨R1, hR1⟩ := List.getLast?_eq_some_iff.1 hlast
  constructor
  · rw [List.nodup_append]
    refine ⟨List.nodup_cons.2 ⟨fun h => hα (hmem _ h), hnd⟩, by simp, ?_⟩
    intro a ha b hb
    simp only [List.mem_singleton] at hb
    subst hb
    rcases List.mem_cons.1 ha with rfl | ha
    · exact hαβ
    · rintro rfl
      exact hβ (hmem _ ha)
  · have hk' := kalt_of_kcross H _ _
      (kcross_snoc H h2 (q := none) (by simp) R1 (some i) (by rw [← hR1]; exact hk))
    have e : R1 ++ [q, β] = p :: (t ++ [β]) := by
      rw [show R1 ++ [q, β] = (R1 ++ [q]) ++ [β] by simp, ← hR1]
      rfl
    rw [e] at hk'
    exact ⟨i, by simp, h1, hk'⟩

/-- **Q-RM-K.3 (Through Lemma).** -/
theorem q_rm_k_3 : Stmt_Q_RM_K_3 := by
  intro k n hk H
  have hcard : (Finset.univ : Finset (Fin n)).card = n := by simp
  have hIu : IsInterval H Finset.univ := fun _ _ _ _ _ v _ _ => Finset.mem_univ v
  have hend : ∀ i v, IsEnd H i v → IsPort H Finset.univ i v := by
    intro i v hv
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases hv with hv | hv
    · left; intro w _; rw [Fin.le_def, hv]; omega
    · right; intro w _; rw [Fin.le_def]; have := (H i w).isLt; omega
  refine ⟨?_, ?_, ?_⟩
  · intro hn i x y hx hy hxy
    exact crossing H hk _ (by rw [hcard]; exact hn) hIu x i y i (hend i x hx) (hend i y hy)
      (Or.inl hxy)
  · intro hn a b p q _ hp hq hpq
    exact crossing H hk _ (by rw [hcard]; exact hn) hIu p a q b (hend a p hp) (hend b q hq)
      (Or.inl hpq)
  · intro D h2 hI p i q j hp hq hpq
    obtain ⟨l, hl⟩ := crossing H hk D h2 hI p i q j hp hq hpq
    exact ⟨l, hl, fun α β hα hβ hαβ h1 h2 => extend H D p i q j l hl α β hα hβ hαβ h1 h2⟩

end RhoMinK
