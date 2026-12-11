/-
# Moves around a k-cycle

Source: CT-EVEN, FINDINGS R1.6, Lemma E7.1 (landing, two-step, bridge, chord).

A `k`-cycle of a graph `F` is given by a function `cyc : ℕ → V` with period `k` (`IsCyc F k cyc`).
Each move is a `k`-path of `F`, so its two ends are adjacent after one more round.

* `IsCyc.path_from` / `IsCyc.path_to` : two-step, `u — cyc j` gives `u — cyc (j ± 2)`.
* `IsCyc.path_bridge`                 : `u — cyc a`, `v — cyc (a - 3)` gives `u — v`.
* `IsCyc.path_chord`                  : `w — cyc u₀`, `w — cyc (u₀ + g)` gives
                                        `cyc (u₀ + 1) — cyc (u₀ + g + 2)`.
* `IsCyc.path_land`                   : a path of length `l ≤ k - 1` from `u` to `cyc s`, off the
                                        cycle except for its end, gives `u — cyc (s - l - 1)`.

Status: 0 `sorry`, 0 `axiom`.
-/
import CycbpEven.ListPath

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

/-- `cyc 0, cyc 1, …, cyc (k-1)` is a `k`-cycle of `F`; `cyc` is extended with period `k`. -/
structure IsCyc (F : SimpleGraph V) (k : ℕ) (cyc : ℕ → V) : Prop where
  adj : ∀ i, F.Adj (cyc i) (cyc (i + 1))
  per : ∀ i, cyc (i + k) = cyc i
  inj : ∀ i j, i ≤ j → j < i + k → cyc i = cyc j → i = j

def fromFn (u : V) (cyc : ℕ → V) (j t : ℕ) : V := if t = 0 then u else cyc (j + (t - 1))

def toFn (u : V) (cyc : ℕ → V) (i k t : ℕ) : V := if t + 1 < k then cyc (i + t) else u

def bridgeFn (u v : V) (cyc : ℕ → V) (a k t : ℕ) : V :=
  if t = 0 then u else if t + 1 < k then cyc (a + (t - 1)) else v

def chordFn (w : V) (cyc : ℕ → V) (u0 g k t : ℕ) : V :=
  if t < g then cyc (u0 + 1 + t) else if t = g then w else cyc (u0 + k - (t - g - 1))

def landFn (A : ℕ → V) (cyc : ℕ → V) (s l t : ℕ) : V :=
  if t ≤ l then A (l - t) else cyc (s + (t - l))

namespace IsCyc

variable {F : SimpleGraph V} {k : ℕ} {cyc : ℕ → V}

theorem mono {F' : SimpleGraph V} (h : IsCyc F k cyc) (hF : F ≤ F') : IsCyc F' k cyc :=
  ⟨fun i => hF (h.adj i), h.per, h.inj⟩

theorem inj2 (h : IsCyc F k cyc) {i j : ℕ} (h1 : i < j + k) (h2 : j < i + k)
    (e : cyc i = cyc j) : i = j := by
  rcases Nat.le_total i j with hij | hij
  · exact h.inj i j hij h2 e
  · exact (h.inj j i hij h1 e.symm).symm

theorem per_mul (h : IsCyc F k cyc) (i : ℕ) : ∀ n, cyc (i + n * k) = cyc i
  | 0 => by simp
  | n + 1 => by rw [Nat.add_one_mul, ← Nat.add_assoc, h.per, per_mul h i n]

theorem mod (h : IsCyc F k cyc) (i : ℕ) : cyc i = cyc (i % k) := by
  have e := h.per_mul (i % k) (i / k)
  rw [Nat.mod_add_div' i k] at e
  exact e

theorem asc (h : IsCyc F k cyc) : ∀ p q, q = p + 1 → F.Adj (cyc p) (cyc q) := by
  rintro p q rfl
  exact h.adj p

theorem desc (h : IsCyc F k cyc) : ∀ p q, p = q + 1 → F.Adj (cyc p) (cyc q) := by
  rintro p q rfl
  exact (h.adj q).symm

/-- `u, cyc j, cyc (j+1), …, cyc (j+k-2)`. -/
theorem path_from (h : IsCyc F k cyc) (hk : 2 ≤ k) {u : V} (hu : ∀ i, u ≠ cyc i) {j : ℕ}
    (hadj : F.Adj u (cyc j)) : HasKPath F k u (cyc (j + (k - 2))) := by
  have hsp : ∀ q, q = j → F.Adj u (cyc q) := by rintro q rfl; exact hadj
  refine IsPathFn.hasKPath (f := fromFn u cyc j) ⟨by omega, ?_, ?_, ?_, ?_⟩
  · unfold fromFn
    rw [if_pos rfl]
  · unfold fromFn
    rw [if_neg (by omega), show k - 1 - 1 = k - 2 by omega]
  · intro t ht
    unfold fromFn
    split_ifs <;>
      first
        | (exfalso; omega)
        | exact hsp _ (by omega)
        | exact h.asc _ _ (by omega)
  · intro s t hs ht e
    unfold fromFn at e
    split_ifs at e <;>
      first
        | omega
        | exact absurd e (hu _)
        | exact absurd e.symm (hu _)
        | (have := h.inj2 (by omega) (by omega) e; omega)

/-- `cyc i, cyc (i+1), …, cyc (i+k-2), u`. -/
theorem path_to (h : IsCyc F k cyc) (hk : 2 ≤ k) {u : V} (hu : ∀ i, u ≠ cyc i) {i : ℕ}
    (hadj : F.Adj u (cyc (i + (k - 2)))) : HasKPath F k (cyc i) u := by
  have hsp : ∀ q, q = i + (k - 2) → F.Adj (cyc q) u := by rintro q rfl; exact hadj.symm
  refine IsPathFn.hasKPath (f := toFn u cyc i k) ⟨by omega, ?_, ?_, ?_, ?_⟩
  · unfold toFn
    rw [if_pos (by omega), Nat.add_zero]
  · unfold toFn
    rw [if_neg (by omega)]
  · intro t ht
    unfold toFn
    split_ifs <;>
      first
        | exact hsp _ (by omega)
        | exact h.asc _ _ (by omega)
  · intro s t hs ht e
    unfold toFn at e
    split_ifs at e <;>
      first
        | omega
        | exact absurd e (hu _)
        | exact absurd e.symm (hu _)
        | (have := h.inj2 (by omega) (by omega) e; omega)

/-- `u, cyc a, cyc (a+1), …, cyc (a+k-3), v`. -/
theorem path_bridge (h : IsCyc F k cyc) (hk : 3 ≤ k) {u v : V} (hu : ∀ i, u ≠ cyc i)
    (hv : ∀ i, v ≠ cyc i) (huv : u ≠ v) {a : ℕ} (hua : F.Adj u (cyc a))
    (hva : F.Adj v (cyc (a + (k - 3)))) : HasKPath F k u v := by
  have hsp : ∀ q, q = a → F.Adj u (cyc q) := by rintro q rfl; exact hua
  have hsp' : ∀ q, q = a + (k - 3) → F.Adj (cyc q) v := by rintro q rfl; exact hva.symm
  refine IsPathFn.hasKPath (f := bridgeFn u v cyc a k) ⟨by omega, ?_, ?_, ?_, ?_⟩
  · unfold bridgeFn
    rw [if_pos rfl]
  · unfold bridgeFn
    rw [if_neg (by omega), if_neg (by omega)]
  · intro t ht
    unfold bridgeFn
    split_ifs <;>
      first
        | (exfalso; omega)
        | exact hsp _ (by omega)
        | exact hsp' _ (by omega)
        | exact h.asc _ _ (by omega)
  · intro s t hs ht e
    unfold bridgeFn at e
    split_ifs at e <;>
      first
        | omega
        | exact absurd e huv
        | exact absurd e.symm huv
        | exact absurd e (hu _)
        | exact absurd e.symm (hu _)
        | exact absurd e (hv _)
        | exact absurd e.symm (hv _)
        | (have := h.inj2 (by omega) (by omega) e; omega)

/-- `cyc (u₀+1), …, cyc (u₀+g), w, cyc (u₀+k), cyc (u₀+k-1), …, cyc (u₀+g+2)`. -/
theorem path_chord (h : IsCyc F k cyc) {w : V} (hw : ∀ i, w ≠ cyc i) {u0 g : ℕ} (hg : 1 ≤ g)
    (hgk : g + 2 ≤ k) (h0 : F.Adj w (cyc u0)) (h1 : F.Adj w (cyc (u0 + g))) :
    HasKPath F k (cyc (u0 + 1)) (cyc (u0 + g + 2)) := by
  have hsp : ∀ q, q = u0 + g → F.Adj (cyc q) w := by rintro q rfl; exact h1.symm
  have hsp' : ∀ q, q = u0 + k → F.Adj w (cyc q) := by
    rintro q rfl
    rw [h.per]
    exact h0
  refine IsPathFn.hasKPath (f := chordFn w cyc u0 g k) ⟨by omega, ?_, ?_, ?_, ?_⟩
  · unfold chordFn
    rw [if_pos (by omega), Nat.add_zero]
  · unfold chordFn
    rw [if_neg (by omega), if_neg (by omega),
      show u0 + k - (k - 1 - g - 1) = u0 + g + 2 by omega]
  · intro t ht
    unfold chordFn
    split_ifs <;>
      first
        | (exfalso; omega)
        | exact hsp _ (by omega)
        | exact hsp' _ (by omega)
        | exact h.asc _ _ (by omega)
        | exact h.desc _ _ (by omega)
  · intro s t hs ht e
    unfold chordFn at e
    split_ifs at e <;>
      first
        | omega
        | exact absurd e (hw _)
        | exact absurd e.symm (hw _)
        | (have := h.inj2 (by omega) (by omega) e; omega)

/-- Landing: `A l, …, A 1, A 0 = cyc s, cyc (s+1), …, cyc (s+k-1-l)`. -/
theorem path_land (h : IsCyc F k cyc) {A : ℕ → V} {s l : ℕ} (hl : 1 ≤ l) (hlk : l + 1 ≤ k)
    (hA0 : A 0 = cyc s) (hoff : ∀ i, 1 ≤ i → i ≤ l → ∀ m, A i ≠ cyc m)
    (hadj : ∀ i, i < l → F.Adj (A i) (A (i + 1)))
    (hinj : ∀ i j, i ≤ l → j ≤ l → A i = A j → i = j) :
    HasKPath F k (A l) (cyc (s + (k - 1 - l))) := by
  have hdn : ∀ p q, p = q + 1 → p ≤ l → F.Adj (A p) (A q) := by
    rintro p q rfl hp
    exact (hadj q (by omega)).symm
  have hsp : ∀ p q, p = 0 → q = s + 1 → F.Adj (A p) (cyc q) := by
    rintro p q rfl rfl
    rw [hA0]
    exact h.adj s
  refine IsPathFn.hasKPath (f := landFn A cyc s l) ⟨by omega, ?_, ?_, ?_, ?_⟩
  · unfold landFn
    rw [if_pos (Nat.zero_le l), Nat.sub_zero]
  · unfold landFn
    by_cases hc : k - 1 ≤ l
    · rw [if_pos hc, show l - (k - 1) = 0 by omega, hA0, show k - 1 - l = 0 by omega,
        Nat.add_zero]
    · rw [if_neg hc]
  · intro t ht
    unfold landFn
    split_ifs <;>
      first
        | (exfalso; omega)
        | exact hdn _ _ (by omega) (by omega)
        | exact hsp _ _ (by omega) (by omega)
        | exact h.asc _ _ (by omega)
  · intro a b ha hb e
    unfold landFn at e
    split_ifs at e with h1 h2 h2
    · have := hinj _ _ (by omega) (by omega) e
      omega
    · by_cases h3 : l - a = 0
      · rw [h3, hA0] at e
        have := h.inj2 (by omega) (by omega) e
        omega
      · exact absurd e (hoff _ (by omega) (by omega) _)
    · by_cases h3 : l - b = 0
      · rw [h3, hA0] at e
        have := h.inj2 (by omega) (by omega) e
        omega
      · exact absurd e.symm (hoff _ (by omega) (by omega) _)
    · have := h.inj2 (by omega) (by omega) e
      omega

end IsCyc

end Cycbp
