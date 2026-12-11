import FMS1.Support.Even.Lower.ClosedMod

/-!
# Support `evl.closed_odd`: in a `C_k`-closed graph (`k` even) a path of odd length `m ≥ k²` has adjacent ends

From `closed_path_adj_mod`: `f a ~ f c` whenever `c − a ≡ 1 (mod k−2)`, `a < c ≤ m`. Write
`m ≡ 1 + 2p (mod k−2)` with `0 ≤ p < (k−2)/2` and `W = k/2 − 1 − p`. The `k` distinct indices
`0, 1, …, 2p, 2p+(k−1), 2p+(k−2), 2p+(k−2)+(k−1), 2p+2(k−2), …, 2p+W(k−2), m`
(`2p` unit steps, `W` rounds "up `k−1`, down `1`", one final jump `≡ 1`, of size `≥ k−1` as
`m ≥ k²`) form a `k`-vertex path in `G` from `f 0` to `f m`; closedness gives the edge.
-/

namespace Cycbp

universe u

/-- A sub-path `f a, …, f (a + l)` of a path-function. -/
theorem IsPathFn.sub_closedOdd {V : Type u} {G : SimpleGraph V} {n : ℕ} {f : ℕ → V} {x y : V}
    (hf : IsPathFn G n f x y) (a l : ℕ) (h : a + l + 1 ≤ n) :
    IsPathFn G (l + 1) (fun i => f (a + i)) (f a) (f (a + l)) where
  pos := by omega
  start := by simp
  stop := by simp
  adj i hi := by
    have := hf.adj (a + i) (by omega)
    rwa [show a + i + 1 = a + (i + 1) by omega] at this
  inj i j hi hj e := by
    have := hf.inj (a + i) (a + j) (by omega) (by omega) e
    omega

/-- Appending a new vertex to a path-function. -/
theorem IsPathFn.append_closedOdd {V : Type u} {G : SimpleGraph V} {n : ℕ} {g : ℕ → V} {u v w : V}
    (hg : IsPathFn G n g u v) (hvw : G.Adj v w) (hnew : ∀ i, i < n → g i ≠ w) :
    IsPathFn G (n + 1) (fun i => if i < n then g i else w) u w where
  pos := by omega
  start := by
    show (if 0 < n then g 0 else w) = u
    rw [if_pos hg.pos, hg.start]
  stop := by
    show (if n + 1 - 1 < n then g (n + 1 - 1) else w) = w
    rw [if_neg (by omega)]
  adj i hi := by
    show G.Adj (if i < n then g i else w) (if i + 1 < n then g (i + 1) else w)
    by_cases h : i + 1 < n
    · rw [if_pos (by omega), if_pos h]
      exact hg.adj i h
    · rw [if_pos (by omega), if_neg h]
      have hi' : i = n - 1 := by omega
      rw [hi', hg.stop]
      exact hvw
  inj i j hi hj e := by
    change (if i < n then g i else w) = (if j < n then g j else w) at e
    by_cases h1 : i < n <;> by_cases h2 : j < n
    · rw [if_pos h1, if_pos h2] at e
      exact hg.inj i j h1 h2 e
    · rw [if_pos h1, if_neg h2] at e
      exact absurd e (hnew i h1)
    · rw [if_neg h1, if_pos h2] at e
      exact absurd e.symm (hnew j h2)
    · omega

/-- The zig-zag: `j` rounds "up `k−1`, down `1`". -/
theorem zig_closedOdd {V : Type u} {G : SimpleGraph V} {k m : ℕ} (hk : 4 ≤ k)
    (hcl : ∀ x y, x ≠ y → HasKPath G k x y → G.Adj x y) {f : ℕ → V} {x y : V}
    (hf : IsPathFn G (m + 1) f x y) :
    ∀ (j n a : ℕ) (g : ℕ → V), IsPathFn G n g (f 0) (f a) →
      (∀ i, i < n → ∃ l, l ≤ a + 1 ∧ g i = f l) → a + j * (k - 2) + 1 ≤ m →
      ∃ g' : ℕ → V, IsPathFn G (n + 2 * j) g' (f 0) (f (a + j * (k - 2))) ∧
        ∀ i, i < n + 2 * j → ∃ l, l ≤ a + j * (k - 2) + 1 ∧ g' i = f l := by
  intro j
  induction j with
  | zero =>
    intro n a g hg hinv _
    exact ⟨g, by simpa using hg, by simpa using hinv⟩
  | succ j ih =>
    intro n a g hg hinv hb
    have e1 : (j + 1) * (k - 2) = (k - 2) + j * (k - 2) := by ring
    rw [e1] at hb ⊢
    rw [show a + ((k - 2) + j * (k - 2)) = (a + (k - 2)) + j * (k - 2) by ring,
      show n + 2 * (j + 1) = (n + 2) + 2 * j by ring]
    have hb' : a + (k - 2) + 1 ≤ m := by
      generalize j * (k - 2) = E at hb
      omega
    -- the jump `f a ~ f (a + (k-2) + 1)`
    have adj1 : G.Adj (f a) (f (a + (k - 2) + 1)) := by
      have hs := hf.sub_closedOdd a (k - 2 + 1) (by omega)
      have := closed_path_adj_mod hk hcl hs (by
        rw [show k - 2 + 1 = 1 + (k - 2) by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)])
      rwa [show a + (k - 2 + 1) = a + (k - 2) + 1 by omega] at this
    have hnew1 : ∀ i, i < n → g i ≠ f (a + (k - 2) + 1) := by
      intro i hi h
      obtain ⟨l, hl, e⟩ := hinv i hi
      have := hf.inj l (a + (k - 2) + 1) (by omega) (by omega) (e.symm.trans h)
      omega
    have hg1 := hg.append_closedOdd adj1 hnew1
    have adj2 : G.Adj (f (a + (k - 2) + 1)) (f (a + (k - 2))) :=
      (hf.adj (a + (k - 2)) (by omega)).symm
    have hnew2 : ∀ i, i < n + 1 →
        (fun i => if i < n then g i else f (a + (k - 2) + 1)) i ≠ f (a + (k - 2)) := by
      intro i hi h
      change (if i < n then g i else f (a + (k - 2) + 1)) = f (a + (k - 2)) at h
      by_cases h1 : i < n
      · rw [if_pos h1] at h
        obtain ⟨l, hl, e⟩ := hinv i h1
        have := hf.inj l (a + (k - 2)) (by omega) (by omega) (e.symm.trans h)
        omega
      · rw [if_neg h1] at h
        have := hf.inj _ _ (by omega) (by omega) h
        omega
    have hg2 := hg1.append_closedOdd adj2 hnew2
    refine ih (n + 2) (a + (k - 2)) _ hg2 ?_ (by omega)
    intro i hi
    change ∃ l, l ≤ a + (k - 2) + 1 ∧ (if i < n + 1 then
      (if i < n then g i else f (a + (k - 2) + 1)) else f (a + (k - 2))) = f l
    by_cases h1 : i < n
    · rw [if_pos (by omega), if_pos h1]
      obtain ⟨l, hl, e⟩ := hinv i h1
      exact ⟨l, by omega, e⟩
    · by_cases h2 : i < n + 1
      · rw [if_pos h2, if_neg h1]
        exact ⟨_, le_refl _, rfl⟩
      · rw [if_neg h2]
        exact ⟨_, by omega, rfl⟩

theorem closed_path_adj_odd {V : Type u} {G : SimpleGraph V} {k m : ℕ} (hk : 4 ≤ k)
    (heven : Even k) (hcl : ∀ x y, x ≠ y → HasKPath G k x y → G.Adj x y) {f : ℕ → V} {x y : V}
    (hf : IsPathFn G (m + 1) f x y) (hodd : Odd m) (hm : k ^ 2 ≤ m) : G.Adj x y := by
  obtain ⟨e, he⟩ := heven
  obtain ⟨t, ht⟩ := hodd
  set d := k - 2 with hd
  have hdk : k = d + 2 := by omega
  have hdm := Nat.div_add_mod m d
  set q := m / d
  set r := m % d
  have hrd : r < d := Nat.mod_lt _ (by omega)
  have hP : d * q = 2 * ((e - 1) * q) := by
    rw [show d = 2 * (e - 1) by omega, mul_assoc]
  have hr_odd : r % 2 = 1 := by
    generalize (e - 1) * q = Q at hP
    omega
  set p := r / 2
  have hp : r = 2 * p + 1 := by omega
  set W := e - 1 - p
  have hW : 2 * p + 2 * W = d := by omega
  -- the number of full rounds fits: `q ≥ W + 1`
  have hq : W + 1 ≤ q := by
    by_contra hq
    push Not at hq
    have h1 : d * q ≤ d * W := Nat.mul_le_mul_left d (by omega)
    have h2 : 2 * (d * W) ≤ d * d := by nlinarith
    rw [hdk] at hm
    nlinarith
  obtain ⟨s, hs⟩ : ∃ s, q = W + 1 + s := ⟨q - (W + 1), by omega⟩
  set A := 2 * p + W * d with hA
  have hmA : m = A + (d * (1 + s) + 1) := by
    have : d * q = W * d + d * (1 + s) := by rw [hs]; ring
    omega
  have hds : d ≤ d * (1 + s) := Nat.le_mul_of_pos_right d (by omega)
  -- start: the unit steps `0, 1, …, 2p`
  have h0 := hf.sub_closedOdd 0 (2 * p) (by omega)
  simp only [Nat.zero_add] at h0
  have hinv0 : ∀ i, i < 2 * p + 1 → ∃ l, l ≤ 2 * p + 1 ∧ f i = f l :=
    fun i hi => ⟨i, by omega, rfl⟩
  obtain ⟨g, hg, hginv⟩ := zig_closedOdd hk hcl hf W (2 * p + 1) (2 * p) f h0 hinv0
    (by rw [← hd]; omega)
  rw [← hd] at hg hginv
  -- final jump `f A ~ f m`
  have hadj : G.Adj (f A) (f m) := by
    have hs' := hf.sub_closedOdd A (m - A) (by omega)
    have := closed_path_adj_mod hk hcl hs' (by
      rw [show m - A = 1 + d * (1 + s) by omega, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by omega)])
    rwa [show A + (m - A) = m by omega] at this
  have hnew : ∀ i, i < 2 * p + 1 + 2 * W → g i ≠ f m := by
    intro i hi h
    obtain ⟨l, hl, el⟩ := hginv i hi
    have := hf.inj l m (by omega) (by omega) (el.symm.trans h)
    omega
  have hfin := hg.append_closedOdd hadj hnew
  rw [show 2 * p + 1 + 2 * W + 1 = k by omega] at hfin
  have hne : f 0 ≠ f m := by
    intro h
    have := hf.inj 0 m (by omega) (by omega) h
    omega
  have := hcl _ _ hne hfin.hasKPath
  rw [hf.start] at this
  have hy := hf.stop
  rw [show m + 1 - 1 = m by omega] at hy
  rwa [hy] at this

end Cycbp
