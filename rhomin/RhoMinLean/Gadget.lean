/-
# Concrete chains (NEST §1) and their edges (E)

A chain at (even) offset `p`: piece `j < K` occupies positions [offs j, offs (j+1)), offs (j+1) = offs j + r j + 3,
with values offs j + gadV (r j) (g j) k at position offs j + k: Y(τ) = (0, r+2, τ+2, 1) with τ = g j of odd size
r j (NEST's gadget). If `eps`, one fixed point offs K is appended. `Fits f P` says the permutation values `f`
have this shape. `isChain_of_fits` proves the hypotheses of the abstract chain (`IsChain`) for the orientation
`Arc f` — this is NEST (E), oriented.
-/
import RhoMinLean.Orient
import RhoMinLean.ChainBound
import Mathlib.Order.Interval.Finset.Nat

namespace RhoMin

structure Pieces where
  p : ℕ
  K : ℕ
  r : ℕ → ℕ
  g : ℕ → ℕ → ℕ
  eps : Bool

/-- The values of the gadget Y(g) of size r + 3 (positions 0, 1, 2..r+1, r+2). -/
def gadV (r : ℕ) (g : ℕ → ℕ) (k : ℕ) : ℕ :=
  if k = 0 then 0 else if k = 1 then r + 2 else if k ≤ r + 1 then g (k - 2) + 2 else 1

namespace Pieces

def offs (P : Pieces) (j : ℕ) : ℕ := P.p + ∑ i ∈ Finset.range j, (P.r i + 3)

theorem offs_zero (P : Pieces) : P.offs 0 = P.p := by simp [offs]

theorem offs_succ (P : Pieces) (j : ℕ) : P.offs (j + 1) = P.offs j + P.r j + 3 := by
  simp only [offs, Finset.sum_range_succ]; omega

theorem offs_le (P : Pieces) {i j : ℕ} (h : i ≤ j) : P.offs i ≤ P.offs j := by
  induction j with
  | zero => rw [Nat.le_zero.1 h]
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with h' | h'
    · have := ih (by omega); rw [offs_succ]; omega
    · rw [show i = j + 1 by omega]

theorem offs_lt (P : Pieces) {i j : ℕ} (h : i < j) : P.offs (i + 1) ≤ P.offs j := P.offs_le h

theorem offs_ge (P : Pieces) (j : ℕ) : P.p ≤ P.offs j := by
  have := P.offs_le (Nat.zero_le j); rwa [offs_zero] at this

def toData (P : Pieces) : ChainData where
  K := P.K
  z := P.offs
  a j := P.offs j + 1
  b j := P.offs j + P.r j + 2
  c j := P.offs j + 2
  w j := P.offs j + P.r j + 1
  I j := Finset.Ico (P.offs j + 2) (P.offs j + 2 + P.r j)
  X := Finset.Ico P.p (P.offs P.K + if P.eps then 1 else 0)

theorem mem_M (P : Pieces) (j x : ℕ) :
    x ∈ P.toData.M j ↔ P.offs j < x ∧ x < P.offs (j + 1) := by
  simp only [ChainData.M, toData, Finset.mem_insert, Finset.mem_Ico, offs_succ]
  omega

theorem mem_I (P : Pieces) (j x : ℕ) :
    x ∈ P.toData.I j ↔ P.offs j + 2 ≤ x ∧ x < P.offs j + 2 + P.r j := by
  simp [toData]

theorem mem_X (P : Pieces) (x : ℕ) :
    x ∈ P.toData.X ↔ P.p ≤ x ∧ x < P.offs P.K + if P.eps then 1 else 0 := by
  simp [toData]

/-- Every position of the chain lies in a block, or is the appended point. -/
theorem locate (P : Pieces) {u : ℕ} (hu : P.p ≤ u) :
    ∀ K, u < P.offs K → ∃ j < K, P.offs j ≤ u ∧ u < P.offs (j + 1)
  | 0, h => by rw [offs_zero] at h; omega
  | K + 1, h => by
    by_cases h' : u < P.offs K
    · obtain ⟨j, hj, h1⟩ := locate P hu K h'
      exact ⟨j, by omega, h1⟩
    · exact ⟨K, by omega, by omega, h⟩

end Pieces

structure Fits (f : ℕ → ℕ) (P : Pieces) : Prop where
  peven : P.p % 2 = 0
  rodd : ∀ j < P.K, P.r j % 2 = 1
  gin : ∀ j < P.K, ∀ i < P.r j, P.g j i < P.r j
  ginj : ∀ j < P.K, ∀ i < P.r j, ∀ i' < P.r j, P.g j i = P.g j i' → i = i'
  g0 : ∀ j < P.K, P.g j 0 = 0
  glast : ∀ j < P.K, P.g j (P.r j - 1) = P.r j - 1
  hf : ∀ j < P.K, ∀ k < P.r j + 3, f (P.offs j + k) = P.offs j + gadV (P.r j) (P.g j) k
  heps : P.eps = true → f (P.offs P.K) = P.offs P.K

/-! ### The gadget's values -/

section gad
variable {r : ℕ} {g : ℕ → ℕ} (hr : r % 2 = 1) (gin : ∀ i < r, g i < r)
  (ginj : ∀ i < r, ∀ i' < r, g i = g i' → i = i') (g0 : g 0 = 0) (glast : g (r - 1) = r - 1)
include hr gin

theorem gadV_lt {k : ℕ} (hk : k < r + 3) : gadV r g k < r + 3 := by
  unfold gadV; split_ifs <;> try omega
  have := gin (k - 2) (by omega); omega

theorem gadV_int {k : ℕ} (h1 : 2 ≤ k) (h2 : k ≤ r + 1) :
    2 ≤ gadV r g k ∧ gadV r g k ≤ r + 1 := by
  unfold gadV; split_ifs <;> try omega
  have := gin (k - 2) (by omega); omega

/-- Inverting the values at the four special places. -/
theorem gadV_eq_zero {k : ℕ} (hk : k < r + 3) : gadV r g k = 0 ↔ k = 0 := by
  unfold gadV; split_ifs <;> constructor <;> intro h <;> first | contradiction | omega

theorem gadV_eq_one {k : ℕ} (hk : k < r + 3) : gadV r g k = 1 ↔ k = r + 2 := by
  unfold gadV; split_ifs <;> constructor <;> intro h <;> first | contradiction | omega

theorem gadV_eq_top {k : ℕ} (hk : k < r + 3) : gadV r g k = r + 2 ↔ k = 1 := by
  unfold gadV; split_ifs <;> constructor <;> intro h <;> try (first | contradiction | omega)
  have := gin (k - 2) (by omega); omega

include ginj g0 in
theorem gadV_eq_two {k : ℕ} (hk : k < r + 3) : gadV r g k = 2 ↔ k = 2 := by
  unfold gadV
  split_ifs with h0 h1 h2 <;> try (constructor <;> intro h <;> first | contradiction | omega)
  constructor
  · intro h
    have := ginj (k - 2) (by omega) 0 (by omega) (by rw [g0]; omega); omega
  · intro h; subst h; simp [g0]

include ginj glast in
theorem gadV_eq_rp1 {k : ℕ} (hk : k < r + 3) : gadV r g k = r + 1 ↔ k = r + 1 := by
  unfold gadV
  split_ifs with h0 h1 h2 <;> try (constructor <;> intro h <;> first | contradiction | omega)
  constructor
  · intro h
    have := ginj (k - 2) (by omega) (r - 1) (by omega) (by rw [glast]; omega); omega
  · intro h; subst h; rw [show r + 1 - 2 = r - 1 by omega, glast]; omega

end gad


/-- **(E) inside one gadget**, oriented: the arcs between two positions of a block (local coordinates). -/
theorem local_arc {r : ℕ} {g : ℕ → ℕ} (hr : r % 2 = 1) (gin : ∀ i < r, g i < r)
    (ginj : ∀ i < r, ∀ i' < r, g i = g i' → i = i') (g0 : g 0 = 0) (glast : g (r - 1) = r - 1)
    {k k' : ℕ} (hk : k < r + 3) (hk' : k' < r + 3)
    (h : ((k + 1 = k' ∨ k' + 1 = k) ∧ k % 2 = 0) ∨
      ((gadV r g k + 1 = gadV r g k' ∨ gadV r g k' + 1 = gadV r g k) ∧ k % 2 = 1)) :
    (2 ≤ k ∧ k ≤ r + 1 ∧ 2 ≤ k' ∧ k' ≤ r + 1) ∨ (k = 0 ∧ k' = 1) ∨ (k = 2 ∧ k' = 1) ∨
      (k = r + 1 ∧ k' = r + 2) ∨ (k = 1 ∧ k' = r + 1) ∨ (k = r + 2 ∧ k' = 0) ∨
      (k = r + 2 ∧ k' = 2) := by
  rcases h with ⟨h, hpar⟩ | ⟨h, hpar⟩
  · omega
  · have l' := gadV_lt hr gin hk'
    have hk3 : k = 1 ∨ k = r + 2 ∨ (3 ≤ k ∧ k ≤ r) := by omega
    rcases hk3 with rfl | rfl | ⟨h3, h4⟩
    · have v1 : gadV r g 1 = r + 2 := (gadV_eq_top hr gin hk).2 rfl
      rw [v1] at h
      have : gadV r g k' = r + 1 := by omega
      have := (gadV_eq_rp1 hr gin ginj glast hk').1 this
      omega
    · have v1 : gadV r g (r + 2) = 1 := (gadV_eq_one hr gin hk).2 rfl
      rw [v1] at h
      rcases h with h | h
      · have := (gadV_eq_two hr gin ginj g0 hk').1 h.symm; omega
      · have := (gadV_eq_zero hr gin hk').1 (by omega); omega
    · have i1 := gadV_int hr gin (k := k) (by omega) (by omega)
      by_cases hk'0 : k' = 0
      · subst hk'0
        have := (gadV_eq_zero hr gin hk').2 rfl; omega
      by_cases hk'1 : k' = 1
      · subst hk'1
        have e := (gadV_eq_top hr gin hk').2 rfl
        have : gadV r g k = r + 1 := by omega
        have := (gadV_eq_rp1 hr gin ginj glast hk).1 this; omega
      by_cases hk'2 : k' = r + 2
      · subst hk'2
        have e := (gadV_eq_one hr gin hk').2 rfl
        have : gadV r g k = 2 := by omega
        have := (gadV_eq_two hr gin ginj g0 hk).1 this; omega
      omega


section fits
variable {f : ℕ → ℕ} {P : Pieces}

theorem offs_even (hF : Fits f P) : ∀ j ≤ P.K, P.offs j % 2 = 0
  | 0, _ => by rw [P.offs_zero]; exact hF.peven
  | j + 1, hj => by
    have := offs_even hF j (by omega)
    have := hF.rodd j (by omega)
    rw [P.offs_succ]; omega

theorem offs_strict (P : Pieces) {i j : ℕ} (h : i < j) : P.offs i < P.offs j := by
  have := P.offs_lt h; have := P.offs_succ i; omega

theorem fval (hF : Fits f P) {j : ℕ} (hj : j < P.K) {u : ℕ} (h1 : P.offs j ≤ u)
    (h2 : u < P.offs (j + 1)) : f u = P.offs j + gadV (P.r j) (P.g j) (u - P.offs j) := by
  have := hF.hf j hj (u - P.offs j) (by rw [P.offs_succ] at h2; omega)
  rwa [show P.offs j + (u - P.offs j) = u by omega] at this

/-! Small arithmetic facts, kept out of the big context (omega is slow there). -/

theorem ar_crossP {o r u v : ℕ} (ho : o % 2 = 0) (hr : r % 2 = 1) (hu1 : o ≤ u) (hu2 : u < o + r + 3)
    (hv : o + r + 3 ≤ v) (h : (u + 1 = v ∨ v + 1 = u) ∧ u % 2 = 0) : False := by omega

theorem ar_crossV {o F o' F' r : ℕ} (hF : F < r + 3) (hle : o + r + 3 ≤ o')
    (h : o + F + 1 = o' + F' ∨ o' + F' + 1 = o + F) : F = r + 2 ∧ F' = 0 ∧ o' = o + r + 3 := by
  omega

theorem ar_crossP' {o' r' u v : ℕ} (ho : o' % 2 = 0) (hr : r' % 2 = 1) (hv1 : o' ≤ v)
    (hv2 : v < o' + r' + 3) (hu : o' + r' + 3 ≤ u) (h : (u + 1 = v ∨ v + 1 = u) ∧ u % 2 = 0) :
    u = o' + r' + 3 ∧ v = o' + r' + 2 := by omega

theorem ar_crossV' {o F o' F' r' : ℕ} (hF' : F' < r' + 3) (hle : o' + r' + 3 ≤ o)
    (h : o + F + 1 = o' + F' ∨ o' + F' + 1 = o + F) : F = 0 := by omega

/-- **(E), oriented**: every arc between two positions of the chain is an arc inside one interior, one of
the six arcs of a gadget, or one of the two arcs between consecutive pieces. -/
theorem arc_cases (hF : Fits f P) {u v : ℕ} (hu : u ∈ P.toData.X) (hv : v ∈ P.toData.X)
    (h : Arc f u v) :
    ∃ j < P.K,
      (P.offs j + 2 ≤ u ∧ u ≤ P.offs j + P.r j + 1 ∧ P.offs j + 2 ≤ v ∧ v ≤ P.offs j + P.r j + 1) ∨
      (u = P.offs j ∧ v = P.offs j + 1) ∨ (u = P.offs j + 2 ∧ v = P.offs j + 1) ∨
      (u = P.offs j + P.r j + 1 ∧ v = P.offs j + P.r j + 2) ∨
      (u = P.offs j + 1 ∧ v = P.offs j + P.r j + 1) ∨ (u = P.offs j + P.r j + 2 ∧ v = P.offs j) ∨
      (u = P.offs j + P.r j + 2 ∧ v = P.offs j + 2) ∨
      (u = P.offs (j + 1) ∧ v = P.offs j + P.r j + 2) ∨ (u = P.offs j + 1 ∧ v = P.offs (j + 1)) := by
  rw [Pieces.mem_X] at hu hv
  have loc : ∀ x, P.p ≤ x → x < P.offs P.K + (if P.eps then 1 else 0) →
      (∃ j < P.K, P.offs j ≤ x ∧ x < P.offs (j + 1)) ∨ (x = P.offs P.K ∧ P.eps = true) := by
    intro x h1 h2
    by_cases hx : x < P.offs P.K
    · exact Or.inl (P.locate h1 P.K hx)
    · right
      cases he : P.eps
      · simp [he] at h2; omega
      · simp [he] at h2; exact ⟨by omega, rfl⟩
  unfold Arc PN VN at h
  have hKe := offs_even hF P.K le_rfl
  rcases loc u hu.1 hu.2 with ⟨j, hj, hu1, hu2⟩ | ⟨hu0, he⟩ <;>
    rcases loc v hv.1 hv.2 with ⟨j', hj', hv1, hv2⟩ | ⟨hv0, he'⟩
  · have hs := P.offs_succ j
    have hs' := P.offs_succ j'
    have hfu := fval hF hj hu1 hu2
    have hfv := fval hF hj' hv1 hv2
    have hev := offs_even hF j hj.le
    have hev' := offs_even hF j' hj'.le
    have hr := hF.rodd j hj
    have hr' := hF.rodd j' hj'
    obtain ⟨k, rfl⟩ : ∃ k, u = P.offs j + k := ⟨u - P.offs j, by omega⟩
    obtain ⟨k', rfl⟩ : ∃ k', v = P.offs j' + k' := ⟨v - P.offs j', by omega⟩
    simp only [Nat.add_sub_cancel_left] at hfu hfv
    have hk : k < P.r j + 3 := by omega
    have hk' : k' < P.r j' + 3 := by omega
    have lu := gadV_lt hr (hF.gin j hj) hk
    have lv := gadV_lt hr' (hF.gin j' hj') hk'
    rw [hfu, hfv] at h
    rcases lt_trichotomy j j' with hjj | rfl | hjj
    · have hm := P.offs_lt hjj
      rw [hs] at hm
      rcases h with h | ⟨h, _⟩
      · exact (ar_crossP hev hr (Nat.le_add_right _ _) (by omega) (by omega) h).elim
      · obtain ⟨e1, e2, e3⟩ := ar_crossV lu hm h
        have := (gadV_eq_top hr (hF.gin j hj) hk).1 e1
        have := (gadV_eq_zero hr' (hF.gin j' hj') hk').1 e2
        subst_vars
        refine ⟨j, hj, ?_⟩
        iterate 8 right
        exact ⟨rfl, by rw [hs]; omega⟩
    · have := local_arc hr (hF.gin j hj) (hF.ginj j hj) (hF.g0 j hj) (hF.glast j hj) hk hk' (by
        rcases h with ⟨h, hp⟩ | ⟨h, hp⟩
        · left; refine ⟨by omega, by omega⟩
        · right; refine ⟨by omega, by omega⟩)
      refine ⟨j, hj, ?_⟩
      rcases this with ⟨a1, a2, a3, a4⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨by omega, by omega, by omega, by omega⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, rfl⟩))))))
    · have hm := P.offs_lt hjj
      rw [hs'] at hm
      rcases h with h | ⟨h, hp⟩
      · obtain ⟨e1, e2⟩ := ar_crossP' hev' hr' (Nat.le_add_right _ _) (by omega) (by omega) h
        refine ⟨j', hj', ?_⟩
        iterate 7 right
        left; exact ⟨by rw [hs']; omega, by omega⟩
      · have e1 := ar_crossV' lv hm h
        have := (gadV_eq_zero hr (hF.gin j hj) hk).1 e1
        subst this; omega
  · -- v is the appended point
    have hs := P.offs_succ j
    have hfu := fval hF hj hu1 hu2
    have hev := offs_even hF j hj.le
    have hr := hF.rodd j hj
    have hle := P.offs_le (show j + 1 ≤ P.K by omega)
    rw [hs] at hle
    have hfv := hF.heps he'
    subst hv0
    obtain ⟨k, rfl⟩ : ∃ k, u = P.offs j + k := ⟨u - P.offs j, by omega⟩
    simp only [Nat.add_sub_cancel_left] at hfu
    have hk : k < P.r j + 3 := by omega
    have lu := gadV_lt hr (hF.gin j hj) hk
    rw [hfu, hfv] at h
    rcases h with h | ⟨h, _⟩
    · exact (ar_crossP hev hr (Nat.le_add_right _ _) (by omega) hle h).elim
    · obtain ⟨e1, -, e3⟩ := ar_crossV (F' := 0) lu hle (by omega)
      have := (gadV_eq_top hr (hF.gin j hj) hk).1 e1
      subst this
      refine ⟨j, hj, ?_⟩
      iterate 8 right
      exact ⟨rfl, by rw [hs]; omega⟩
  · -- u is the appended point
    have hs' := P.offs_succ j'
    have hev' := offs_even hF j' hj'.le
    have hr' := hF.rodd j' hj'
    have hle := P.offs_le (show j' + 1 ≤ P.K by omega)
    rw [hs'] at hle
    subst hu0
    rcases h with h | ⟨_, hp⟩
    · obtain ⟨e1, e2⟩ := ar_crossP' hev' hr' hv1 (by omega) hle h
      refine ⟨j', hj', ?_⟩
      iterate 7 right
      left; exact ⟨by rw [hs']; omega, e2⟩
    · omega
  · subst hu0; subst hv0
    exfalso; rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> omega

theorem isChain_of_fits (hF : Fits f P) : IsChain (Arc f) P.toData where
  cover := by
    intro x hx
    rw [Pieces.mem_X] at hx
    show x = P.offs 0 ∨ ∃ j < P.K, x ∈ P.toData.M j ∨ x = P.offs (j + 1)
    by_cases hxK : x < P.offs P.K
    · obtain ⟨j, hj, h1, h2⟩ := P.locate hx.1 P.K hxK
      by_cases hxj : x = P.offs j
      · rcases j with _ | j
        · left; exact hxj
        · right; exact ⟨j, by omega, Or.inr hxj⟩
      · right; exact ⟨j, hj, Or.inl ((P.mem_M j x).2 ⟨by omega, h2⟩)⟩
    · have hx2 := hx.2
      have : x = P.offs P.K := by split_ifs at hx2 <;> omega
      rcases hK : P.K with _ | K
      · left; rw [this, hK]
      · right; exact ⟨K, by omega, Or.inr (by rw [this, hK])⟩
  Mdisj := by
    intro i hi j hj hij x hxi hxj
    rw [P.mem_M] at hxi hxj
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · have := P.offs_lt h; omega
    · have := P.offs_lt h; omega
  zM := by
    intro i hi j hj hx
    change P.offs i ∈ P.toData.M j at hx
    rw [P.mem_M] at hx
    rcases Nat.lt_or_ge j i with h | h
    · have := P.offs_le (show j + 1 ≤ i from h); omega
    · have := P.offs_le h; omega
  zne := by
    intro i hi j hj h
    change P.offs i = P.offs j at h
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h' | h'
    · have := offs_strict P h'; omega
    · have := offs_strict P h'; omega
  aI := by intro j hj; simp [Pieces.toData]
  bI := by intro j hj; simp [Pieces.toData] <;> omega
  ab := by intro j hj; simp [Pieces.toData] <;> omega
  inM := by
    intro j hj u v hu hv huM hvM huv
    rw [P.mem_M] at huM hvM
    obtain ⟨j', hj', hc⟩ := arc_cases hF hu hv huv
    show (u = P.offs j ∧ v = P.offs j + 1) ∨ (u = P.offs (j + 1) ∧ v = P.offs j + P.r j + 2)
    have hs := P.offs_succ j
    have hs' := P.offs_succ j'
    rcases lt_trichotomy j j' with h | rfl | h
    · have := P.offs_lt h
      rcases hc with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · rcases hc with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · have := P.offs_lt h
      rcases hc with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
  outM := by
    intro j hj u v hu hv huM hvM huv
    rw [P.mem_M] at huM hvM
    obtain ⟨j', hj', hc⟩ := arc_cases hF hu hv huv
    show (u = P.offs j + 1 ∧ v = P.offs (j + 1)) ∨ (u = P.offs j + P.r j + 2 ∧ v = P.offs j)
    have hs := P.offs_succ j
    have hs' := P.offs_succ j'
    rcases lt_trichotomy j j' with h | rfl | h
    · have := P.offs_lt h
      rcases hc with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · rcases hc with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · have := P.offs_lt h
      rcases hc with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
  inI := by
    intro j hj u v hu hv huI hvI huv
    rw [P.mem_I] at huI hvI
    obtain ⟨j', hj', hc⟩ := arc_cases hF hu hv huv
    show (u = P.offs j + 1 ∧ v = P.offs j + P.r j + 1) ∨ (u = P.offs j + P.r j + 2 ∧ v = P.offs j + 2)
    have hs := P.offs_succ j
    have hs' := P.offs_succ j'
    rcases lt_trichotomy j j' with h | rfl | h
    · have := P.offs_lt h
      rcases hc with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · rcases hc with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · have := P.offs_lt h
      rcases hc with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
  outI := by
    intro j hj u v hu hv huI hvI huv
    rw [P.mem_I] at huI hvI
    obtain ⟨j', hj', hc⟩ := arc_cases hF hu hv huv
    show (u = P.offs j + 2 ∧ v = P.offs j + 1) ∨ (u = P.offs j + P.r j + 1 ∧ v = P.offs j + P.r j + 2)
    have hs := P.offs_succ j
    have hs' := P.offs_succ j'
    rcases lt_trichotomy j j' with h | rfl | h
    · have := P.offs_lt h
      rcases hc with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · rcases hc with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · have := P.offs_lt h
      rcases hc with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega

end fits

end RhoMin
