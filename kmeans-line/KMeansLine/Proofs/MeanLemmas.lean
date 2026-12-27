import KMeansLine.Defs.Mean
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic

namespace KMeansLine

variable {n : ℕ} {x : Fin n → ℝ}

/-- The number of points `x_{a+1}, ..., x_c`. -/
theorem mean_card {a c : ℕ} (hc : c ≤ n) :
    (Finset.univ.filter (fun p : Fin n => a ≤ p.val ∧ p.val < c)).card = c - a := by
  rw [← Nat.card_Ico, ← Finset.card_map Fin.valEmbedding]
  congr 1
  ext r
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico,
    Fin.valEmbedding_apply]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact hp
  · intro h
    exact ⟨⟨r, by omega⟩, h, rfl⟩

/-- `(c - a) m(a,c)` is the sum of the points, also for `a = c`. -/
theorem mean_mul (x : Fin n → ℝ) {a c : ℕ} (hac : a ≤ c) :
    ((c : ℝ) - a) * mean x a c = ∑ p : Fin n with a ≤ p.val ∧ p.val < c, x p := by
  rcases hac.eq_or_lt with rfl | h
  · rw [sub_self, zero_mul, Finset.filter_false_of_mem, Finset.sum_empty]
    intro p _
    omega
  · have : (a : ℝ) < c := by exact_mod_cast h
    unfold mean
    exact mul_div_cancel₀ _ (by linarith)

/-- Splitting a block of points at `e`. -/
theorem mean_split (x : Fin n → ℝ) {a e c : ℕ} (h1 : a ≤ e) (h2 : e ≤ c) :
    ((c : ℝ) - a) * mean x a c =
      ((e : ℝ) - a) * mean x a e + ((c : ℝ) - e) * mean x e c := by
  rw [mean_mul x h1, mean_mul x h2, mean_mul x (h1.trans h2), ← Finset.sum_union]
  · congr 1
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · rw [Finset.disjoint_left]
    intro p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega

/-- An upper bound of the points of a block bounds its mean. -/
theorem mean_le_of_forall {a c : ℕ} {M : ℝ} (hac : a < c) (hc : c ≤ n)
    (h : ∀ p : Fin n, a ≤ p.val → p.val < c → x p ≤ M) : mean x a c ≤ M := by
  have h0 : (a : ℝ) < c := by exact_mod_cast hac
  have h1 := Finset.sum_le_card_nsmul
    (Finset.univ.filter (fun p : Fin n => a ≤ p.val ∧ p.val < c)) x M (by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact h p hp.1 hp.2)
  rw [mean_card hc, nsmul_eq_mul, Nat.cast_sub hac.le, ← mean_mul x hac.le] at h1
  exact le_of_mul_le_mul_left h1 (by linarith)

/-- A lower bound of the points of a block bounds its mean. -/
theorem mean_ge_of_forall {a c : ℕ} {M : ℝ} (hac : a < c) (hc : c ≤ n)
    (h : ∀ p : Fin n, a ≤ p.val → p.val < c → M ≤ x p) : M ≤ mean x a c := by
  have h0 : (a : ℝ) < c := by exact_mod_cast hac
  have h1 := Finset.card_nsmul_le_sum
    (Finset.univ.filter (fun p : Fin n => a ≤ p.val ∧ p.val < c)) x M (by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact h p hp.1 hp.2)
  rw [mean_card hc, nsmul_eq_mul, Nat.cast_sub hac.le, ← mean_mul x hac.le] at h1
  exact le_of_mul_le_mul_left h1 (by linarith)

/-- The mean of one point. -/
theorem mean_single (x : Fin n → ℝ) {q c : ℕ} (r : Fin n) (hq : r.val = q) (hc : r.val + 1 = c) :
    mean x q c = x r := by
  apply le_antisymm
  · apply mean_le_of_forall (by omega) (by omega)
    intro p h1 h2
    rw [show p = r from Fin.ext (by omega)]
  · apply mean_ge_of_forall (by omega) (by omega)
    intro p h1 h2
    rw [show p = r from Fin.ext (by omega)]

/-- `m(a,c) ≤ x_c`. -/
theorem mean_le_last (hx : Monotone x) {a c : ℕ} (hac : a < c) (r : Fin n) (hr : r.val + 1 = c) :
    mean x a c ≤ x r :=
  mean_le_of_forall hac (by omega) fun p _ h => hx (Fin.le_def.2 (by omega))

/-- `x_{a+1} ≤ m(a,c)`. -/
theorem mean_ge_first (hx : Monotone x) {a c : ℕ} (hac : a < c) (hc : c ≤ n) (r : Fin n)
    (hr : r.val = a) : x r ≤ mean x a c :=
  mean_ge_of_forall hac hc fun p h _ => hx (Fin.le_def.2 (by omega))

/-- Consecutive blocks have ordered means. -/
theorem mean_le_mean_next (hx : Monotone x) {a e c : ℕ} (h1 : a < e) (h2 : e < c) (hc : c ≤ n) :
    mean x a e ≤ mean x e c :=
  (mean_le_last hx h1 ⟨e - 1, by omega⟩ (by simp only; omega)).trans
    (mean_ge_of_forall h2 hc fun p h _ => hx (Fin.le_def.2 (by simp only; omega)))

/-- `m` is increasing in the right end. -/
theorem mean_mono_right (hx : Monotone x) {a c c' : ℕ} (h1 : a < c) (h2 : c ≤ c') (hc : c' ≤ n) :
    mean x a c ≤ mean x a c' := by
  rcases h2.eq_or_lt with rfl | h
  · exact le_rfl
  · have h3 := mean_le_mean_next hx h1 h hc
    have h4 := mean_split x h1.le h2
    have h5 : (a : ℝ) < c := by exact_mod_cast h1
    have h6 : (c : ℝ) < c' := by exact_mod_cast h
    have h7 := mul_le_mul_of_nonneg_left h3 (sub_nonneg.2 h6.le)
    refine le_of_mul_le_mul_left (a := (c' : ℝ) - a) ?_ (by linarith)
    linarith

/-- `m` is increasing in the left end. -/
theorem mean_mono_left (hx : Monotone x) {a a' c : ℕ} (h1 : a ≤ a') (h2 : a' < c) (hc : c ≤ n) :
    mean x a c ≤ mean x a' c := by
  rcases h1.eq_or_lt with rfl | h
  · exact le_rfl
  · have h3 := mean_le_mean_next hx h h2 hc
    have h4 := mean_split x h1 h2.le
    have h5 : (a : ℝ) < a' := by exact_mod_cast h
    have h6 : (a' : ℝ) < c := by exact_mod_cast h2
    have h7 := mul_le_mul_of_nonneg_left h3 (sub_nonneg.2 h5.le)
    refine le_of_mul_le_mul_left (a := (c : ℝ) - a) ?_ (by linarith)
    linarith

/-- `m` is increasing in both ends. -/
theorem mean_mono (hx : Monotone x) {a a' c c' : ℕ} (h1 : a < c) (h2 : a' < c') (ha : a ≤ a')
    (hcc : c ≤ c') (hc : c' ≤ n) : mean x a c ≤ mean x a' c' :=
  (mean_mono_right hx h1 hcc hc).trans (mean_mono_left hx ha h2 hc)

end KMeansLine
