/-
# Lemma C (FINDINGS R1.4; ledger Q-CT-STRUCT.3 = NGT-D1): the lollipop

L_k = the path p_1 … p_k plus the chord p_1 p_3 (here on `Fin k`, vertex `p_j` ↦ `j - 1`).
For odd k ≥ 5: ⟨L_k⟩ = K_k, and the pair p_{m−1} p_{m+1} (m = (k+3)/2) is not an edge of G_{(k−1)/2};
hence τ_k(L_k) ≥ (k+1)/2.

Status: see the end of the file.
-/
import FMS1.Cycbp.Embed

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

/-! ## Lemma C0: degree-2 vertices in a graph of order exactly k -/

/-- **Lemma C0(a).** On exactly `k ≥ 4` vertices, if `v` is adjacent to `a` and `b` and to nothing
else, and `a`, `b` are not adjacent, then they are not adjacent one round later. -/
theorem C0a [Fintype V] {G : SimpleGraph V} {k : ℕ} (hk : 4 ≤ k) (hV : Fintype.card V = k)
    {v a b : V} (hva : G.Adj v a) (hvb : G.Adj v b) (hN : ∀ w, G.Adj v w → w = a ∨ w = b)
    (hab : ¬ G.Adj a b) : ¬ (step k G).Adj a b := by
  rintro (h | ⟨-, hp⟩)
  · exact hab h
  obtain ⟨f, hf⟩ := hp.exists_isPathFn
  obtain ⟨i, hi, rfl⟩ := hf.surj hV v
  have hi0 : i ≠ 0 := by
    rintro rfl
    exact G.ne_of_adj hva hf.start
  have hik : i ≠ k - 1 := by
    rintro rfl
    exact G.ne_of_adj hvb hf.stop
  rcases hf.interior (by omega) (by omega) hN with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · -- f (i-1) = a = f 0 and f (i+1) = b = f (k-1): then i = 1 and k = 3
    have h1 := hf.inj _ _ (by omega) (by omega) (e1.trans hf.start.symm)
    have h2 := hf.inj _ _ (by omega) (by omega) (e2.trans hf.stop.symm)
    omega
  · -- f (i-1) = b = f (k-1): impossible since i - 1 < k - 1
    have h1 := hf.inj _ _ (by omega) (by omega) (e1.trans hf.stop.symm)
    omega

/-- Auxiliary for C0(b): a `k`-path from `v` whose second vertex is `b` cannot also pass through the
other neighbour `a` of `v`, if `a` has only one neighbour besides `v`. -/
theorem C0b_aux [Fintype V] {G : SimpleGraph V} {k : ℕ} (hV : Fintype.card V = k)
    {v a b a' w : V} {f : ℕ → V} (hf : IsPathFn G k f v w) (h1 : f 1 = b) (hab : a ≠ b)
    (hav : a ≠ v) (haw : a ≠ w) (hNa : ∀ u, G.Adj a u → u = v ∨ u = a') : False := by
  obtain ⟨j, hj, rfl⟩ := hf.surj hV a
  have hj0 : j ≠ 0 := by rintro rfl; exact hav hf.start
  have hjk : j ≠ k - 1 := by rintro rfl; exact haw hf.stop
  rcases hf.interior (by omega) (by omega) hNa with ⟨e1, -⟩ | ⟨-, e2⟩
  · -- f (j-1) = v = f 0, so j = 1 and a = f 1 = b
    have := hf.inj _ _ (by omega) (by have := hf.pos; omega) (e1.trans hf.start.symm)
    exact hab (by rw [show j = 1 by omega]; exact h1)
  · -- f (j+1) = v = f 0: impossible
    have := hf.inj _ _ (by omega) (by have := hf.pos; omega) (e2.trans hf.start.symm)
    omega

/-- **Lemma C0(b).** On exactly `k ≥ 3` vertices, if `v` has exactly the neighbours `a ≠ b`, and `a`
and `b` each have exactly one neighbour besides `v`, then `v` gains no neighbour in one round. -/
theorem C0b [Fintype V] {G : SimpleGraph V} {k : ℕ} (hk : 3 ≤ k) (hV : Fintype.card V = k)
    {v a b a' b' : V} (hva : G.Adj v a) (hvb : G.Adj v b) (hab : a ≠ b)
    (hN : ∀ w, G.Adj v w → w = a ∨ w = b)
    (hNa : ∀ u, G.Adj a u → u = v ∨ u = a') (hNb : ∀ u, G.Adj b u → u = v ∨ u = b') :
    ∀ w, (step k G).Adj v w → w = a ∨ w = b := by
  intro w hw
  by_cases hG : G.Adj v w
  · exact hN w hG
  rcases hw with h | ⟨-, hp⟩
  · exact absurd h hG
  by_contra hwab
  push Not at hwab
  obtain ⟨f, hf⟩ := hp.exists_isPathFn
  have hf1 : G.Adj v (f 1) := by
    have := hf.adj 0 (by omega)
    rwa [hf.start] at this
  rcases hN _ hf1 with e | e
  · exact C0b_aux hV hf e hab.symm (G.ne_of_adj hvb).symm hwab.2.symm hNb
  · exact C0b_aux hV hf e hab (G.ne_of_adj hva).symm hwab.1.symm hNa

/-! ## The lollipop L_k on `Fin k`: vertex `j` is `p_{j+1}` -/

/-- `L_k`: the path `0 – 1 – ⋯ – (k-1)` plus the chord `0 – 2`. -/
def lollipop (k : ℕ) : SimpleGraph (Fin k) where
  Adj x y := x.val + 1 = y.val ∨ y.val + 1 = x.val ∨ (x.val = 0 ∧ y.val = 2) ∨ (x.val = 2 ∧ y.val = 0)
  symm := ⟨fun x y h => by omega⟩
  loopless := ⟨fun x h => by omega⟩

theorem lollipop_adj {k : ℕ} {x y : Fin k} :
    (lollipop k).Adj x y ↔
      (x.val + 1 = y.val ∨ y.val + 1 = x.val ∨ (x.val = 0 ∧ y.val = 2) ∨ (x.val = 2 ∧ y.val = 0)) :=
  Iff.rfl

/-- `v` is adjacent exactly to `v - 1` and `v + 1` (by value). -/
def Mid {k : ℕ} (G : SimpleGraph (Fin k)) (v : Fin k) : Prop :=
  ∀ w : Fin k, G.Adj v w ↔ (w.val + 1 = v.val ∨ v.val + 1 = w.val)

theorem lollipop_mid {k : ℕ} (v : Fin k) (h3 : 3 ≤ v.val) (_h : v.val + 2 ≤ k) :
    Mid (lollipop k) v := by
  intro w
  rw [lollipop_adj]
  omega

/-- In `L_k`, a `k`-path starting at `p_k` runs `p_k, p_{k-1}, …, p_3`. -/
theorem lol_forced {k : ℕ} (hk : 5 ≤ k) {f : ℕ → Fin k} {z y : Fin k}
    (hf : IsPathFn (lollipop k) k f z y) (hz : z.val = k - 1) :
    ∀ t, t + 3 ≤ k → (f t).val = k - 1 - t := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro ht
    rcases Nat.lt_or_ge t 2 with h2 | h2
    · rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
      · rw [hf.start, hz, Nat.sub_zero]
      · have := hf.adj 0 (by omega)
        rw [hf.start, Nat.zero_add, lollipop_adj] at this
        omega
    · -- f (t-1) has value k - t ∈ [3, k-2]; its path-neighbours are f (t-2) (value k-t+1) and f t
      have h1 := ih (t - 1) (by omega) (by omega)
      have h2' := ih (t - 2) (by omega) (by omega)
      have hmid := lollipop_mid (f (t - 1)) (by omega) (by omega)
      have hi := hf.interior (i := t - 1) (by omega) (by omega)
        (a := ⟨k - t + 1, by omega⟩) (b := ⟨k - t - 1, by omega⟩) (fun w hw => by
          rw [hmid w] at hw
          rcases hw with hw | hw
          · right; ext; simp only; omega
          · left; ext; simp only; omega)
      rw [show t - 1 - 1 = t - 2 by omega, show t - 1 + 1 = t by omega] at hi
      rcases hi with ⟨-, e⟩ | ⟨e, -⟩
      · rw [e]; simp only; omega
      · have := congrArg Fin.val e; simp only at this; omega

/-- In `L_k`, a `k`-path between non-adjacent vertices joins `p_k` to `p_1` or `p_2`. -/
theorem lol_path_end {k : ℕ} (hk : 5 ≤ k) {f : ℕ → Fin k} {x y : Fin k}
    (hf : IsPathFn (lollipop k) k f x y) :
    (x.val = k - 1 ∧ y.val ≤ 1) ∨ (y.val = k - 1 ∧ x.val ≤ 1) := by
  have hV : Fintype.card (Fin k) = k := Fintype.card_fin k
  -- the end vertex p_k (value k-1) has a single neighbour, so it is an end of the path
  obtain ⟨i, hi, hfi⟩ := hf.surj hV ⟨k - 1, by omega⟩
  have hend : i = 0 ∨ i = k - 1 := by
    by_contra hc
    push Not at hc
    have hint := hf.interior (i := i) (by omega) (by omega)
      (a := ⟨k - 2, by omega⟩) (b := ⟨k - 2, by omega⟩) (fun w hw => by
        rw [hfi, lollipop_adj] at hw
        left; ext; simp only at hw ⊢; omega)
    have e : f (i - 1) = f (i + 1) := by
      rcases hint with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
    have := hf.inj _ _ (by omega) (by omega) e
    omega
  -- the other end: the vertex after the forced run p_k, …, p_3
  have last : ∀ {g : ℕ → Fin k} {z w : Fin k}, IsPathFn (lollipop k) k g z w → z.val = k - 1 →
      w.val ≤ 1 := by
    intro g z w hg hz
    have hforced := lol_forced hk hg hz
    by_contra hw
    push Not at hw
    have hwk := w.isLt
    have e := hforced (k - 1 - w.val) (by omega)
    have e' : g (k - 1 - w.val) = g (k - 1) := by
      rw [hg.stop]; ext; rw [e]; omega
    have := hg.inj _ _ (by omega) (by omega) e'
    omega
  rcases hend with rfl | rfl
  · left
    rw [hf.start] at hfi
    exact ⟨by rw [hfi], last hf (by rw [hfi])⟩
  · right
    rw [hf.stop] at hfi
    exact ⟨by rw [hfi], last hf.reverse (by rw [hfi])⟩

/-- Round 1 adds no edge at `p_3, …, p_{k-1}` (values `2 … k-2`). -/
theorem lol_round1 {k : ℕ} (hk : 5 ≤ k) (v : Fin k) (h2 : 2 ≤ v.val) (h : v.val + 2 ≤ k) :
    ∀ w, (step k (lollipop k)).Adj v w → (lollipop k).Adj v w := by
  rintro w (hw | ⟨-, hp⟩)
  · exact hw
  obtain ⟨f, hf⟩ := hp.exists_isPathFn
  have := lol_path_end hk hf
  omega

/-- `p_4, …` keep degree 2: after `i + 1` rounds every vertex with value in `[3+i, k-2-i]` is
adjacent exactly to its two path-neighbours. -/
theorem lol_mid {k : ℕ} (hk : 5 ≤ k) :
    ∀ i (v : Fin k), 3 + i ≤ v.val → v.val + 2 + i ≤ k → Mid (proc k (lollipop k) (i + 1)) v := by
  have hV : Fintype.card (Fin k) = k := Fintype.card_fin k
  intro i
  induction i with
  | zero =>
    intro v h3 h w
    rw [proc_succ, proc_zero]
    constructor
    · intro hw
      have := lol_round1 hk v (by omega) (by omega) w hw
      rw [lollipop_adj] at this
      omega
    · intro hw
      exact le_step k _ ((lollipop_mid v (by omega) (by omega) w).mpr hw)
  | succ i ih =>
    intro v h3 h
    let a : Fin k := ⟨v.val - 1, by omega⟩
    let b : Fin k := ⟨v.val + 1, by omega⟩
    have hv := ih v (by omega) (by omega)
    have ha := ih a (by simp only [a]; omega) (by simp only [a]; omega)
    have hb := ih b (by simp only [b]; omega) (by simp only [b]; omega)
    have key := C0b (G := proc k (lollipop k) (i + 1)) (k := k) (by omega) hV (v := v) (a := a)
      (b := b) (a' := ⟨v.val - 2, by omega⟩) (b' := ⟨v.val + 2, by omega⟩)
      ((hv a).mpr (Or.inl (by simp only [a]; omega))) ((hv b).mpr (Or.inr rfl))
      (by intro e; have := congrArg Fin.val e; simp only [a, b] at this; omega)
      (fun w hw => by
        rw [hv w] at hw
        rcases hw with hw | hw
        · left; ext; simp only [a]; omega
        · right; ext; simp only [b]; omega)
      (fun u hu => by
        rw [ha u] at hu
        rcases hu with hu | hu
        · right; ext; simp only [a] at hu ⊢; omega
        · left; ext; simp only [a] at hu ⊢; omega)
      (fun u hu => by
        rw [hb u] at hu
        rcases hu with hu | hu
        · left; ext; simp only [b] at hu ⊢; omega
        · right; ext; simp only [b] at hu ⊢; omega)
    intro w
    rw [proc_succ]
    constructor
    · intro hw
      rcases key w hw with rfl | rfl
      · left; simp only [a]; omega
      · right; rfl
    · intro hw
      exact le_step k _ ((hv w).mpr hw)

/-- **Lemma C, slow pair.** For odd `k ≥ 5`, with `c = (k+1)/2` (the vertex `p_m`, m = (k+3)/2), the
pair `c - 1, c + 1` (= `p_{m-1}, p_{m+1}`) is not an edge after `(k-1)/2` rounds. -/
theorem lol_slow_pair {k : ℕ} (hk : 5 ≤ k) (hodd : k % 2 = 1) :
    ∀ j, j ≤ (k - 1) / 2 →
      ¬ (proc k (lollipop k) j).Adj ⟨(k + 1) / 2 - 1, by omega⟩ ⟨(k + 1) / 2 + 1, by omega⟩ := by
  have hV : Fintype.card (Fin k) = k := Fintype.card_fin k
  intro j
  induction j with
  | zero =>
    intro _
    rw [proc_zero, lollipop_adj]
    simp only
    omega
  | succ j ih =>
    intro hj
    let c : Fin k := ⟨(k + 1) / 2, by omega⟩
    have hc : c.val = (k + 1) / 2 := rfl
    have hmid : Mid (proc k (lollipop k) j) c := by
      rcases j with _ | i
      · rw [proc_zero]
        exact lollipop_mid c (by rw [hc]; omega) (by rw [hc]; omega)
      · exact lol_mid hk i c (by rw [hc]; omega) (by rw [hc]; omega)
    rw [proc_succ]
    refine C0a (by omega) hV (v := c) (a := ⟨(k + 1) / 2 - 1, by omega⟩) (b := ⟨(k + 1) / 2 + 1, by omega⟩)
      ((hmid _).mpr (Or.inl (by show (k + 1) / 2 - 1 + 1 = (k + 1) / 2; omega)))
      ((hmid _).mpr (Or.inr (show (k + 1) / 2 + 1 = (k + 1) / 2 + 1 from rfl))) (fun w hw => ?_) (ih (by omega))
    rw [hmid w, hc] at hw
    rcases hw with hw | hw
    · left; ext; simp only; omega
    · right; ext; simp only; omega

/-! ## Percolation on `k` vertices around a cycle (order k is outside Lemma 3.5; proved directly) -/

section Cycle

variable {k : ℕ}

/-- The cycle vertex `s mod k`. -/
def rot (hk : 0 < k) (s : ℕ) : Fin k := ⟨s % k, Nat.mod_lt _ hk⟩

theorem rot_val (hk : 0 < k) (s : ℕ) : (rot hk s).val = s % k := rfl

theorem rot_of_lt (hk : 0 < k) {s : ℕ} (hs : s < k) : (rot hk s).val = s := Nat.mod_eq_of_lt hs

theorem rot_add_k (hk : 0 < k) (s : ℕ) : rot hk (s + k) = rot hk s := by
  ext; simp [rot_val]

theorem rot_mod (hk : 0 < k) (s : ℕ) : rot hk (s % k) = rot hk s := by
  ext; simp [rot_val]

theorem rot_inj (hk : 0 < k) {j e₁ e₂ : ℕ} (h₁ : e₁ < k) (h₂ : e₂ < k)
    (h : rot hk (j + e₁) = rot hk (j + e₂)) : e₁ = e₂ := by
  have h' : (j + e₁) % k = (j + e₂) % k := congrArg Fin.val h
  have := Nat.ModEq.add_left_cancel' j h'
  unfold Nat.ModEq at this
  rwa [Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₂] at this

/-- `G` contains the Hamiltonian cycle `0, 1, …, k-1, 0`. -/
def Cyc (hk : 0 < k) (G : SimpleGraph (Fin k)) : Prop := ∀ s, G.Adj (rot hk s) (rot hk (s + 1))

/-- `G` contains the chord `s, s+2` (mod k). -/
def Chord (hk : 0 < k) (G : SimpleGraph (Fin k)) (s : ℕ) : Prop :=
  G.Adj (rot hk s) (rot hk (s + 2))

/-- Consecutive offsets of a path through the cycle vertices `j + e t`: a step of ±1, or ±2 along a
chord that is present. -/
theorem adj_of_offset {hk : 0 < k} {G : SimpleGraph (Fin k)} (hc : Cyc hk G) {j a b : ℕ}
    (h : b = a + 1 ∨ a = b + 1 ∨ (b = a + 2 ∧ Chord hk G (j + a)) ∨ (a = b + 2 ∧ Chord hk G (j + b))) :
    G.Adj (rot hk (j + a)) (rot hk (j + b)) := by
  rcases h with rfl | rfl | ⟨rfl, hch⟩ | ⟨rfl, hch⟩
  · exact hc (j + a)
  · exact (hc (j + b)).symm
  · exact hch
  · exact hch.symm

/-- A path through the cycle vertices `rot (j + e 0), …, rot (j + e (k-1))`, given offsets `e`. -/
theorem isPathFn_offsets {hk : 0 < k} {G : SimpleGraph (Fin k)} (j : ℕ) (e : ℕ → ℕ)
    (hlt : ∀ t, t < k → e t < k) (hinj : ∀ t₁ t₂, t₁ < k → t₂ < k → e t₁ = e t₂ → t₁ = t₂)
    (hadj : ∀ t, t + 1 < k → G.Adj (rot hk (j + e t)) (rot hk (j + e (t + 1)))) :
    IsPathFn G k (fun t => rot hk (j + e t)) (rot hk (j + e 0)) (rot hk (j + e (k - 1))) where
  pos := hk
  start := rfl
  stop := rfl
  adj := hadj
  inj t₁ t₂ h₁ h₂ h := hinj t₁ t₂ h₁ h₂ (rot_inj hk (hlt _ h₁) (hlt _ h₂) h)

/-- **Step (1) of the percolation proof.** A cycle with the chord `j, j+2` gains the chord
`j+1, j+3` one round later, through the Hamiltonian path
`c_{j+1}, c_{j+2}, c_j, c_{j-1}, …, c_{j+3}`. -/
theorem chord_step (hk5 : 5 ≤ k) {G : SimpleGraph (Fin k)} (hc : Cyc (by omega) G) {j : ℕ}
    (hch : Chord (by omega) G j) : Chord (by omega) (step k G) (j + 1) := by
  have hk : 0 < k := by omega
  -- offsets from j: 1, 2, 0, k-1, k-2, …, 3
  let e : ℕ → ℕ := fun t => if t = 0 then 1 else if t = 1 then 2 else if t = 2 then 0 else k + 2 - t
  have e0 : e 0 = 1 := rfl
  have e1 : e 1 = 2 := rfl
  have e2 : e 2 = 0 := rfl
  have e3 : ∀ t, 3 ≤ t → e t = k + 2 - t := fun t ht => by
    simp only [e]; split_ifs <;> omega
  have hp := isPathFn_offsets (hk := hk) (G := G) j e
    (fun t ht => by simp only [e]; split_ifs <;> omega)
    (fun t₁ t₂ h₁ h₂ h => by simp only [e] at h; split_ifs at h <;> omega)
    (fun t ht => by
      rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ 3 ≤ t) with rfl | rfl | rfl | h3
      · rw [e0, e1]; exact adj_of_offset hc (Or.inl rfl)
      · rw [e1, e2]
        exact adj_of_offset hc (Or.inr (Or.inr (Or.inr ⟨rfl, by rw [Nat.add_zero]; exact hch⟩)))
      · -- 0 → k-1 wraps around the cycle
        rw [e2, e3 3 le_rfl, show j + 0 = j + (k + 2 - 3) + 1 - k by omega]
        have : rot hk (j + (k + 2 - 3) + 1 - k) = rot hk (j + (k + 2 - 3) + 1) := by
          rw [show j + (k + 2 - 3) + 1 = (j + (k + 2 - 3) + 1 - k) + k by omega, rot_add_k]
          congr 1
          omega
        rw [this]
        exact (hc _).symm
      · rw [e3 t h3, e3 (t + 1) (by omega)]
        exact adj_of_offset hc (Or.inr (Or.inl (by omega))))
  have hlast : e (k - 1) = 3 := by rw [e3 _ (by omega)]; omega
  rw [e0, hlast, show j + 3 = j + 1 + 2 by omega] at hp
  refine Or.inr ⟨?_, hp.hasKPath⟩
  intro h
  have := rot_inj hk (j := j) (e₁ := 1) (e₂ := 3) (by omega) (by omega)
    (by rw [show j + 3 = j + 1 + 2 by omega]; exact h)
  omega

/-- **Step (2) of the percolation proof.** If `G` contains the square of the cycle, the next graph is
complete: for `3 ≤ d ≤ k-3` the zig-zag `c_0, …, c_{d-1}, c_{d+1}, c_{d+3}, …, …, c_{d+2}, c_d` is a
Hamiltonian path from `c_0` to `c_d` (consecutive offsets differ by 1 or 2). -/
theorem step_top_of_square (hk5 : 5 ≤ k) {G : SimpleGraph (Fin k)} (hc : Cyc (by omega) G)
    (hsq : ∀ s, Chord (by omega) G s) : step k G = ⊤ := by
  have hk : 0 < k := by omega
  ext x y
  simp only [top_adj]
  constructor
  · intro h; exact (step k G).ne_of_adj h
  intro hxy
  -- y = x + d (mod k) with 1 ≤ d ≤ k - 1
  obtain ⟨d, hd⟩ : ∃ d, d = (y.val + k - x.val) % k := ⟨_, rfl⟩
  have hdk : d < k := hd ▸ Nat.mod_lt _ hk
  have hx : rot hk (x.val + 0) = x := by ext; rw [rot_val, Nat.add_zero, Nat.mod_eq_of_lt x.isLt]
  have hy : rot hk (x.val + d) = y := by
    ext; rw [rot_val, hd, Nat.add_mod_mod, show x.val + (y.val + k - x.val) = y.val + k by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt y.isLt]
  have hd0 : d ≠ 0 := by
    intro h0; apply hxy; rw [← hx, ← hy, h0]
  -- pairs at cyclic distance 1, 2, k-1, k-2 are already edges
  by_cases hsmall : d = 1 ∨ d = 2 ∨ d = k - 1 ∨ d = k - 2
  · apply le_step k G
    rw [← hx, ← hy]
    rcases hsmall with h | h | h | h
    · rw [h]; exact adj_of_offset hc (Or.inl rfl)
    · rw [h]; exact adj_of_offset hc (Or.inr (Or.inr (Or.inl ⟨rfl, hsq _⟩)))
    · -- y + 1 = x (mod k)
      have : rot hk (x.val + 0) = rot hk (x.val + d + 1) := by
        rw [show x.val + d + 1 = x.val + 0 + k by omega, rot_add_k]
      rw [this]; exact (hc _).symm
    · have : rot hk (x.val + 0) = rot hk (x.val + d + 2) := by
        rw [show x.val + d + 2 = x.val + 0 + k by omega, rot_add_k]
      rw [this]; exact (hsq _).symm
  push Not at hsmall
  -- the zig-zag path, by offsets from x
  obtain ⟨D, hD⟩ : ∃ D, D = k - 1 - d := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = (D + 1) / 2 := ⟨_, rfl⟩
  let e : ℕ → ℕ := fun t =>
    if t < d then t else if t < d + q then d + 2 * (t - d) + 1 else d + 2 * (D / 2 - (t - d - q))
  have hD2 : 2 ≤ D := by omega
  have hq1 : 1 ≤ q := by omega
  have he1 : ∀ t, t < d → e t = t := fun t h => by simp [e, h]
  have he2 : ∀ t, d ≤ t → t < d + q → e t = d + 2 * (t - d) + 1 := fun t h h' => by
    simp only [e]; split_ifs <;> omega
  have he3 : ∀ t, d + q ≤ t → e t = d + 2 * (D / 2 - (t - d - q)) := fun t h => by
    simp only [e]; split_ifs <;> omega
  have hp := isPathFn_offsets (hk := hk) (G := G) x.val e
    (fun t ht => by simp only [e]; split_ifs <;> omega)
    (fun t₁ t₂ h₁ h₂ h => by simp only [e] at h; split_ifs at h <;> omega)
    (fun t ht => by
      apply adj_of_offset hc
      rcases (by omega : t + 1 < d ∨ t + 1 = d ∨ (d ≤ t ∧ t + 1 < d + q) ∨ t + 1 = d + q ∨
          d + q ≤ t) with h | h | h | h | h
      · rw [he1 t (by omega), he1 (t + 1) h]; left; rfl
      · rw [he1 t (by omega), he2 (t + 1) (by omega) (by omega)]
        right; right; left; exact ⟨by omega, hsq _⟩
      · rw [he2 t h.1 (by omega), he2 (t + 1) (by omega) h.2]
        right; right; left; exact ⟨by omega, hsq _⟩
      · rw [he2 t (by omega) (by omega), he3 (t + 1) (by omega)]
        rcases Nat.even_or_odd D with ⟨r, hr⟩ | ⟨r, hr⟩
        · left; omega
        · right; left; omega
      · rw [he3 t h, he3 (t + 1) (by omega)]
        right; right; right; exact ⟨by omega, hsq _⟩)
  have h0 : e 0 = 0 := by simp only [e]; split_ifs <;> omega
  have hl : e (k - 1) = d := by simp only [e]; split_ifs <;> omega
  rw [h0, hl, hx, hy] at hp
  exact Or.inr ⟨hxy, hp.hasKPath⟩

end Cycle

/-! ## Lemma C assembled -/

/-- Round 1 closes the cycle: `p_k p_1` (values `k-1`, `0`) is an edge of `G_1`, via the path
`p_k, p_{k-1}, …, p_1`. -/
theorem lol_round1_closes {k : ℕ} (hk5 : 5 ≤ k) :
    (step k (lollipop k)).Adj ⟨k - 1, by omega⟩ ⟨0, by omega⟩ := by
  refine Or.inr ⟨fun h => by have := congrArg Fin.val h; simp only at this; omega, ?_⟩
  refine IsPathFn.hasKPath (f := fun t => ⟨k - 1 - t, by omega⟩) ⟨by omega, rfl, ?_, ?_, ?_⟩
  · ext; simp only; omega
  · intro t ht; rw [lollipop_adj]; simp only; omega
  · intro i j hi hj h; have := congrArg Fin.val h; simp only at this; omega

theorem lol_cyc {k : ℕ} (hk5 : 5 ≤ k) : Cyc (by omega) (proc k (lollipop k) 1) := by
  have hk : 0 < k := by omega
  intro s
  rw [proc_succ, proc_zero, ← rot_mod hk s, ← rot_mod hk (s + 1)]
  have hs := Nat.mod_lt s hk
  rcases (by omega : s % k + 1 < k ∨ s % k = k - 1) with h | h
  · have e : (s + 1) % k = s % k + 1 := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < k by omega), Nat.mod_eq_of_lt h]
    apply le_step
    rw [lollipop_adj, rot_val, rot_val, Nat.mod_mod, Nat.mod_mod, e]
    omega
  · have e : (s + 1) % k = 0 := by
      rw [Nat.add_mod, h, Nat.mod_eq_of_lt (show 1 < k by omega), show k - 1 + 1 = k by omega,
        Nat.mod_self]
    have h1 : rot hk (s % k) = ⟨k - 1, by omega⟩ := by ext; rw [rot_val, Nat.mod_mod, h]
    have h2 : rot hk ((s + 1) % k) = ⟨0, by omega⟩ := by ext; rw [rot_val, Nat.mod_mod, e]
    rw [h1, h2]
    exact lol_round1_closes hk5

/-- **⟨L_k⟩ = K_k** (every odd `k ≥ 5`; in fact every `k ≥ 5`): `G_{k+1}` is complete. -/
theorem lol_percolates {k : ℕ} (hk5 : 5 ≤ k) : proc k (lollipop k) (k + 1) = ⊤ := by
  have hk : 0 < k := by omega
  have hcyc : ∀ t, Cyc hk (proc k (lollipop k) (1 + t)) := fun t s =>
    proc_mono k _ (by omega : 1 ≤ 1 + t) (lol_cyc hk5 s)
  -- the chord `t, t+2` is present after `1 + t` rounds
  have hch : ∀ t, Chord hk (proc k (lollipop k) (1 + t)) t := by
    intro t
    induction t with
    | zero =>
      apply le_step
      rw [lollipop_adj, rot_of_lt hk (by omega), rot_of_lt hk (by omega)]
      omega
    | succ t ih =>
      rw [show 1 + (t + 1) = (1 + t) + 1 by omega, proc_succ]
      exact chord_step hk5 (hcyc t) ih
  have hsq : ∀ s, Chord hk (proc k (lollipop k) k) s := by
    intro s
    have hs := Nat.mod_lt s hk
    have h := proc_mono k _ (by omega : 1 + s % k ≤ k) (hch (s % k))
    have e2 : rot hk (s % k + 2) = rot hk (s + 2) := by
      ext; simp only [rot_val, Nat.mod_add_mod]
    unfold Chord at h ⊢
    rw [rot_mod, e2] at h
    exact h
  rw [proc_succ]
  have hc := hcyc (k - 1)
  rw [show 1 + (k - 1) = k by omega] at hc
  exact step_top_of_square hk5 hc hsq

/-- A pair absent at time `T` and present at time `t` forces `τ > T`. -/
theorem lt_runTime_of_adj {V : Type u} [Finite V] {k : ℕ} {G : SimpleGraph V} {a b : V} {T t : ℕ}
    (hT : ¬ (proc k G T).Adj a b) (ht : (proc k G t).Adj a b) : T < runTime k G := by
  apply lt_runTime
  intro hst
  rcases le_or_gt T t with h | h
  · exact hT (by rw [← proc_eq_of_stable hst t h]; exact ht)
  · exact hT (proc_mono k G h.le ht)

/-- **Lemma C.** For every odd `k ≥ 5`: `⟨L_k⟩ = K_k` and `τ_k(L_k) ≥ (k+1)/2`. -/
theorem lemmaC {k : ℕ} (hk5 : 5 ≤ k) (hodd : Odd k) :
    proc k (lollipop k) (k + 1) = ⊤ ∧ (k + 1) / 2 ≤ runTime k (lollipop k) := by
  have hodd' : k % 2 = 1 := Nat.odd_iff.mp hodd
  refine ⟨lol_percolates hk5, ?_⟩
  have := lt_runTime_of_adj (lol_slow_pair hk5 hodd' ((k - 1) / 2) le_rfl)
    (by rw [lol_percolates hk5]; simp only [top_adj, ne_eq, Fin.mk.injEq]; omega)
  omega

/-- **Lemma C, consequence.** `M_{C_k}(n) ≥ (k+1)/2` for every odd `k ≥ 5` and every `n ≥ k`
(place `L_k` on the first `k` of the `n` vertices; the other vertices are isolated). -/
theorem maxRunTime_ge_lollipop {k n : ℕ} (hk5 : 5 ≤ k) (hodd : Odd k) (hkn : k ≤ n) :
    (k + 1) / 2 ≤ maxRunTime k n := by
  have h := runTime_le_maxRunTime k ((lollipop k).map (Fin.castLEEmb hkn))
  rw [runTime_map] at h
  exact (lemmaC hk5 hodd).2.trans h

end Cycbp
