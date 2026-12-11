/-
# Graphs on exactly `k` vertices, `k` even (CT-EVEN, FINDINGS R1.4, Theorem E4)

`orderk_le_even`: for even `k ≥ 6`, every graph on exactly `k` vertices has running time at most
`k/2 + 1`. If the ends of every Hamiltonian path are adjacent the graph is stable. Otherwise `G_1`
contains a Hamiltonian cycle `C`. If some edge of `G_1` joins two vertices at even distance along
`C`, then `G_1` contains a rotated `J(k,j)` with `j` even and `G_{1+k/2}` is complete (even chord
theorem). Otherwise `G_1` is bipartite with the classes of `C`; if it has a chord at all, the chord
has `j ≥ 3` odd, `G_{k/2}` contains all pairs between the two classes, and no other pair is ever
added; if it has no chord, `G_1 = C` is stable.

`runTime_le_of_card_le`: the same bound for at most `k` vertices (fewer than `k` vertices: no
`k`-path, the graph is stable).

The reduction to a rotated `J(k,j)` follows the published odd case (`FMS1/Cycbp/OrderK.lean`).

Status: 0 `sorry`, 0 `axiom`.
-/
import CycbpEven.ChordEven
import FMS1.Cycbp.OrderK
import FMS1.Support.Even.Upper.BipPres

namespace Cycbp

open SimpleGraph

universe u

variable {k : ℕ}

/-- A chord of a Hamiltonian cycle `E 0, …, E (k-1)` of `G1` gives a rotated copy of `J(k,j)` in
`G1`, `2 ≤ j ≤ k/2`, where `j` has the parity of the sum of the two positions (`k` even). -/
theorem exists_rot {V : Type u} [Fintype V] (hk2 : 2 ≤ k) (hke : k % 2 = 0)
    (hV : Fintype.card V = k) {G1 : SimpleGraph V} {E : Fin k → V} (hEi : Function.Injective E)
    (hcyc : ∀ p q : Fin k, (Jg k 1).Adj p q → G1.Adj (E p) (E q))
    {p q : Fin k} (hpq : G1.Adj (E p) (E q)) (hnc : ¬ (Jg k 1).Adj p q) :
    ∃ (s : Fin k) (j : ℕ) (φ : Fin k ↪ V), 2 ≤ j ∧ 2 * j ≤ k ∧ j % 2 = (p.val + q.val) % 2 ∧
      Function.Surjective φ ∧ (Jg k j).map φ ≤ G1 ∧
      ∀ z : Fin k, φ z = E (cv (by omega) ((s.val : ℤ) + z.val)) := by
  have hk : 0 < k := by omega
  have hp := p.isLt
  have hq := q.isLt
  have hne' : p ≠ q := fun e => G1.ne_of_adj hpq (by rw [e])
  have hpv : p.val ≠ q.val := fun e => hne' (Fin.ext e)
  obtain ⟨d, hd⟩ : ∃ d : ℕ, d = (q.val + k - p.val) % k := ⟨_, rfl⟩
  have hdk : d < k := hd ▸ Nat.mod_lt _ hk
  have hdq : (k : ℤ) ∣ (q.val : ℤ) - (p.val + d) := by
    obtain ⟨m, hm⟩ : ∃ m, m = (q.val + k - p.val) / k := ⟨_, rfl⟩
    have h1 := Nat.mod_add_div (q.val + k - p.val) k
    rw [← hd, ← hm] at h1
    have h2 : ((d + k * m : ℕ) : ℤ) = ((q.val + k - p.val : ℕ) : ℤ) := by rw [h1]
    push_cast [show p.val ≤ q.val + k by omega] at h2
    exact ⟨(m : ℤ) - 1, by linarith⟩
  -- the cyclic distance d is not 0, 1, k-1
  have hd0 : d ≠ 0 := by
    intro h0; rw [h0] at hdq
    apply hpv
    have := cv_eq_of_dvd hk hdq
    rw [Nat.cast_zero, add_zero, cv_self, cv_self] at this
    exact congrArg Fin.val this.symm
  have hd1 : d ≠ 1 ∧ d ≠ k - 1 := by
    constructor
    · intro h1; apply hnc
      have e : cv hk (q.val : ℤ) = cv hk ((p.val : ℤ) + 1) := by
        rw [h1] at hdq; exact cv_eq_of_dvd hk (by push_cast at hdq; exact hdq)
      rw [cv_self] at e
      rw [e]
      have := Jg_cyc hk2 1 (p.val : ℤ)
      rwa [cv_self] at this
    · intro h1; apply hnc
      have e : cv hk (p.val : ℤ) = cv hk ((q.val : ℤ) + 1) := by
        rw [h1] at hdq
        apply cv_eq_of_dvd hk
        obtain ⟨m, hm⟩ := hdq
        exact ⟨-m - 1, by push_cast [show 1 ≤ k by omega] at hm ⊢; linarith⟩
      rw [cv_self] at e
      rw [e]
      have := (Jg_cyc hk2 1 (q.val : ℤ)).symm
      rwa [cv_self] at this
  have hpar : d % 2 = (p.val + q.val) % 2 := by
    have d2 : (2 : ℤ) ∣ (k : ℤ) := Int.dvd_of_emod_eq_zero (by omega)
    have := Int.emod_eq_zero_of_dvd (dvd_trans d2 hdq)
    omega
  obtain ⟨s, t, j, hj2, hjh, hjp, hst, hadj⟩ : ∃ s t : Fin k, ∃ j : ℕ, 2 ≤ j ∧ 2 * j ≤ k ∧
      j % 2 = (p.val + q.val) % 2 ∧ (k : ℤ) ∣ (t.val : ℤ) - (s.val + j) ∧ G1.Adj (E s) (E t) := by
    by_cases hdh : 2 * d ≤ k
    · exact ⟨p, q, d, by omega, hdh, hpar, hdq, hpq⟩
    · refine ⟨q, p, k - d, by omega, by omega, by omega, ?_, hpq.symm⟩
      obtain ⟨m, hm⟩ := hdq
      exact ⟨-m - 1, by push_cast [show d ≤ k by omega]; linarith⟩
  -- the rotation φ(c_x) = E(c_{s+x})
  let φf : Fin k → V := fun z => E (cv hk ((s.val : ℤ) + z.val))
  have hφi : Function.Injective φf := by
    intro z w e
    have e' := hEi e
    have := cv_inj hk (lo := (s.val : ℤ)) (by omega) (by omega) (by omega) (by omega) e'
    exact Fin.ext (by omega)
  let φ : Fin k ↪ V := ⟨φf, hφi⟩
  have hφs : Function.Surjective φ :=
    ((Fintype.bijective_iff_injective_and_card φf).mpr ⟨hφi, by simp [hV]⟩).2
  have hJ : (Jg k j).map φ ≤ G1 := by
    intro a b hab
    rw [SimpleGraph.map_adj] at hab
    obtain ⟨z, w, hzw, rfl, rfl⟩ := hab
    have hz := z.isLt
    have hw := w.isLt
    rw [← cv_self hk z, ← cv_self hk w] at hzw
    change G1.Adj (E (cv hk ((s.val : ℤ) + z.val))) (E (cv hk ((s.val : ℤ) + w.val)))
    rcases Jg_adj_cv hk2 hzw with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have e : cv hk ((s.val : ℤ) + w.val) = cv hk ((s.val : ℤ) + z.val + 1) := by
        apply cv_eq_of_dvd hk
        have := dvd_of_emod_one hk2 h
        rwa [show (s.val : ℤ) + w.val - ((s.val : ℤ) + z.val + 1) = (w.val : ℤ) - z.val - 1 by ring]
      rw [e]; exact hcyc _ _ (Jg_cyc hk2 1 _)
    · have e : cv hk ((s.val : ℤ) + z.val) = cv hk ((s.val : ℤ) + w.val + 1) := by
        apply cv_eq_of_dvd hk
        have := dvd_of_emod_one hk2 h
        rwa [show (s.val : ℤ) + z.val - ((s.val : ℤ) + w.val + 1) = (z.val : ℤ) - w.val - 1 by ring]
      rw [e]; exact (hcyc _ _ (Jg_cyc hk2 1 _)).symm
    · rw [Int.emod_eq_of_lt (by omega) (by omega)] at h1
      rw [Int.emod_eq_of_lt (by omega) (by omega)] at h2
      have ez : cv hk ((s.val : ℤ) + z.val) = s := by rw [h1, add_zero, cv_self]
      have ew : cv hk ((s.val : ℤ) + w.val) = t := by
        rw [h2, ← cv_self hk t]; exact (cv_eq_of_dvd hk hst).symm
      rw [ez, ew]; exact hadj
    · rw [Int.emod_eq_of_lt (by omega) (by omega)] at h1
      rw [Int.emod_eq_of_lt (by omega) (by omega)] at h2
      have ez : cv hk ((s.val : ℤ) + w.val) = s := by rw [h2, add_zero, cv_self]
      have ew : cv hk ((s.val : ℤ) + z.val) = t := by
        rw [h1, ← cv_self hk t]; exact (cv_eq_of_dvd hk hst).symm
      rw [ez, ew]; exact hadj.symm
  exact ⟨s, j, φ, hj2, hjh, hjp, hφs, hJ, fun z => rfl⟩

/-- **Theorem E4 (order exactly `k`).** For even `k ≥ 6` and any graph `G` on exactly `k` vertices,
`τ_k(G) ≤ k/2 + 1`. -/
theorem orderk_le_even {V : Type u} [Fintype V] (hk6 : 6 ≤ k) (hke : k % 2 = 0) (G : SimpleGraph V)
    (hV : Fintype.card V = k) : runTime k G ≤ k / 2 + 1 := by
  have hk : 0 < k := by omega
  have hk2 : 2 ≤ k := by omega
  by_cases hst : ∀ x y, x ≠ y → HasKPath G k x y → G.Adj x y
  · have hs : step k G = G := by
      ext x y
      constructor
      · rintro (h | ⟨hne, hp⟩)
        · exact h
        · exact hst x y hne hp
      · exact Or.inl
    have : runTime k G ≤ 0 := runTime_le (by rw [proc_succ, proc_zero, hs])
    omega
  push Not at hst
  obtain ⟨x, y, hne, hp, hnadj⟩ := hst
  obtain ⟨f, hf⟩ := hp.exists_isPathFn
  -- the Hamiltonian path as a bijection `E : Fin k → V`
  let E : Fin k → V := fun t => f t.val
  have hEi : Function.Injective E := fun s t e => Fin.ext (hf.inj _ _ s.2 t.2 e)
  have hEb : Function.Bijective E :=
    (Fintype.bijective_iff_injective_and_card E).mpr ⟨hEi, by simp [hV]⟩
  set G1 := proc k G 1 with hG1
  have hG1s : G1 = step k G := by rw [hG1, proc_succ, proc_zero]
  -- the Hamiltonian cycle E(0) E(1) ⋯ E(k-1) E(0) in G_1
  have hstep : ∀ p q : Fin k, ((q.val : ℤ) - p.val) % k = 1 → G1.Adj (E p) (E q) := by
    intro p q h
    have hpl := p.isLt
    have hql := q.isLt
    rw [hG1s]
    by_cases hpq : p.val < q.val
    · have e := emod_inj hk (lo := 0) (x := (q.val : ℤ) - p.val) (y := 1) (by omega) (by omega)
        (by omega) (by omega) (by rw [h, Int.emod_eq_of_lt (by omega) (by omega)])
      apply le_step
      have := hf.adj p.val (by omega)
      simp only [E]
      rwa [show q.val = p.val + 1 by omega]
    · have e := emod_inj hk (lo := -(k : ℤ) + 1) (x := (q.val : ℤ) - p.val) (y := 1 - k) (by omega)
        (by omega) (by omega) (by omega)
        (by rw [h, show (1 : ℤ) - k = 1 + k * (-1) by ring, Int.add_mul_emod_self_left,
              Int.emod_eq_of_lt (by omega) (by omega)])
      have hp' : p.val = k - 1 := by omega
      have hq' : q.val = 0 := by omega
      simp only [E, hp', hq']
      rw [hf.start, hf.stop]
      exact Or.inr ⟨hne.symm, hp.symm⟩
  have hcyc : ∀ p q : Fin k, (Jg k 1).Adj p q → G1.Adj (E p) (E q) := by
    intro p q h
    rw [← cv_self hk p, ← cv_self hk q] at h
    rcases Jg_adj_cv hk2 h with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hstep p q h
    · exact (hstep q p h).symm
    · apply hstep p q
      rw [Int.emod_eq_of_lt (by omega) (by omega)] at h1
      rw [Int.emod_eq_of_lt (by omega) (by omega)] at h2
      rw [show (q.val : ℤ) - p.val = 1 by push_cast at h2; omega]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    · apply (hstep q p _).symm
      rw [Int.emod_eq_of_lt (by omega) (by omega)] at h1
      rw [Int.emod_eq_of_lt (by omega) (by omega)] at h2
      rw [show (p.val : ℤ) - q.val = 1 by push_cast at h1; omega]
      exact Int.emod_eq_of_lt (by omega) (by omega)
  have d2 : (2 : ℤ) ∣ (k : ℤ) := Int.dvd_of_emod_eq_zero (by omega)
  by_cases hev : ∃ p q : Fin k, G1.Adj (E p) (E q) ∧ (p.val + q.val) % 2 = 0
  · -- a chord with `j` even: complete after `k/2` more rounds
    obtain ⟨p, q, hpq, hpar⟩ := hev
    have hnc : ¬ (Jg k 1).Adj p q := by
      rintro ⟨-, h⟩
      have f1 := Int.emod_emod_of_dvd ((q.val : ℤ) - p.val) d2
      have f2 := Int.emod_emod_of_dvd ((p.val : ℤ) - q.val) d2
      omega
    obtain ⟨s, j, φ, hj2, hjh, hjp, hφs, hJ, -⟩ := exists_rot hk2 hke hV hEi hcyc hpq hnc
    have htop : proc k G (k / 2 + 1) = ⊤ := by
      apply top_le_iff.mp
      have h1 := proc_le_proc (k := k) hJ (k / 2)
      rw [proc_map, show proc k (Jg k j) (k / 2) = ⊤ from chord_le_half hk6 hke hj2 (by omega) hjh,
        map_top_of_surj φ hφs, hG1, proc_proc] at h1
      exact h1
    exact runTime_le_of_top htop
  push Not at hev
  -- `G_1` is bipartite with the classes of the cycle
  let Eq := Equiv.ofBijective E hEb
  let col : V → Bool := fun v => decide ((Eq.symm v).val % 2 = 1)
  have hc : ∀ a b : V, col a ≠ col b ↔ ((Eq.symm a).val + (Eq.symm b).val) % 2 = 1 := by
    intro a b
    rw [show col a = decide ((Eq.symm a).val % 2 = 1) from rfl,
      show col b = decide ((Eq.symm b).val % 2 = 1) from rfl, ne_eq, decide_eq_decide]
    omega
  have hcol : ∀ a b : V, G1.Adj a b → col a ≠ col b := by
    intro a b hab
    have := hev (Eq.symm a) (Eq.symm b) (by
      change G1.Adj (Eq (Eq.symm a)) (Eq (Eq.symm b))
      rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply])
    exact (hc a b).mpr (by omega)
  let c : G1.Coloring Bool := Coloring.mk col (fun {a b} hab => hcol a b hab)
  have heven : Even k := Nat.even_iff.mpr hke
  by_cases hch : ∃ p q : Fin k, G1.Adj (E p) (E q) ∧ ¬ (Jg k 1).Adj p q
  · -- a chord with `j ≥ 3` odd: all pairs between the classes after `k/2 - 1` more rounds
    obtain ⟨p, q, hpq, hnc⟩ := hch
    obtain ⟨s, j, φ, hj2, hjh, hjp, hφs, hJ, hφ⟩ := exists_rot hk2 hke hV hEi hcyc hpq hnc
    have hpo : (p.val + q.val) % 2 ≠ 0 := hev p q hpq
    have hfull : ∀ a b : V, col a ≠ col b → (proc k G1 (k / 2 - 1)).Adj a b := by
      intro a b hab
      obtain ⟨u, rfl⟩ := hφs a
      obtain ⟨v, rfl⟩ := hφs b
      have h1 := proc_le_proc (k := k) hJ (k / 2 - 1)
      rw [proc_map] at h1
      apply h1
      rw [SimpleGraph.map_adj]
      refine ⟨u, v, chord_bip_le hk6 hke (by omega) (by omega) hjh u v ?_, rfl, rfl⟩
      have hab' := (hc _ _).mp hab
      have eu : Eq.symm (φ u) = cv hk ((s.val : ℤ) + u.val) := by
        rw [hφ u]; exact Equiv.ofBijective_symm_apply_apply E hEb _
      have ev : Eq.symm (φ v) = cv hk ((s.val : ℤ) + v.val) := by
        rw [hφ v]; exact Equiv.ofBijective_symm_apply_apply E hEb _
      rw [eu, ev] at hab'
      have e1 := cv_val hk ((s.val : ℤ) + u.val)
      have e2 := cv_val hk ((s.val : ℤ) + v.val)
      have f1 := Int.emod_emod_of_dvd ((s.val : ℤ) + u.val) d2
      have f2 := Int.emod_emod_of_dvd ((s.val : ℤ) + v.val) d2
      omega
    have hstab : proc k G1 (k / 2 - 1) = proc k G1 (k / 2 - 1 + 1) := by
      apply le_antisymm (proc_mono k G1 (Nat.le_succ _))
      intro a b hab
      exact hfull a b (proc_coloring heven c _ a b hab)
    rw [hG1, proc_proc, proc_proc] at hstab
    have := runTime_le hstab
    omega
  · -- G_1 is the cycle: stable
    push Not at hch
    have hs : step k G1 = G1 := by
      ext a b
      constructor
      · rintro (h | ⟨hab, hp⟩)
        · exact h
        obtain ⟨g, hg⟩ := hp.exists_isPathFn
        have hg' : IsPathFn (Jg k 1) k (fun t => Eq.symm (g t)) (Eq.symm a) (Eq.symm b) :=
          { pos := hg.pos
            start := by rw [hg.start]
            stop := by rw [hg.stop]
            adj := fun t ht => hch _ _ (by
              change G1.Adj (Eq (Eq.symm (g t))) (Eq (Eq.symm (g (t + 1))))
              rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hg.adj t ht)
            inj := fun t₁ t₂ h₁ h₂ e => hg.inj t₁ t₂ h₁ h₂ (Eq.symm.injective e) }
        have := hcyc _ _ (cycle_path_ends (by omega) hg')
        change G1.Adj (Eq (Eq.symm a)) (Eq (Eq.symm b)) at this
        rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
      · exact Or.inl
    have : runTime k G ≤ 1 := runTime_le (by rw [proc_succ k G 1, ← hG1, hs])
    omega

/-- A graph on fewer than `k` vertices has no `k`-path. -/
theorem card_ge_of_hasKPath {V : Type u} [Fintype V] {G : SimpleGraph V} {x y : V}
    (h : HasKPath G k x y) : k ≤ Fintype.card V := by
  obtain ⟨f, hf⟩ := h.exists_isPathFn
  have := Fintype.card_le_of_injective (fun t : Fin k => f t.val)
    (fun s t e => Fin.ext (hf.inj _ _ s.2 t.2 e))
  simpa using this

/-- **The order-`k` bound**, for at most `k` vertices. -/
theorem runTime_le_of_card_le {V : Type u} [Fintype V] (hk6 : 6 ≤ k) (hke : k % 2 = 0)
    (G : SimpleGraph V) (hV : Fintype.card V ≤ k) : runTime k G ≤ k / 2 + 1 := by
  rcases Nat.lt_or_ge (Fintype.card V) k with hlt | hge
  · have hs : step k G = G := by
      ext x y
      constructor
      · rintro (h | ⟨-, hp⟩)
        · exact h
        · have := card_ge_of_hasKPath hp
          omega
      · exact Or.inl
    have : runTime k G ≤ 0 := runTime_le (by rw [proc_succ, proc_zero, hs])
    omega
  · exact orderk_le_even hk6 hke G (le_antisymm hV hge)

end Cycbp
