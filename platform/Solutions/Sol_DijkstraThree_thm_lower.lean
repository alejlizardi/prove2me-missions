import Definitions.Def_DijkstraThree_Legit
import Mathlib.Data.List.Count
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.LinearCombination
import Definitions.Def_DijkstraThree_Exact
import Definitions.Def_DijkstraThree_Run
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Data.Int.Interval

-- from DijkstraThree/Word/Basic.lean
section

/-!
# The word of a configuration

PROOF.md, Section 1. With `N = n - 1`, position `j` (`1 ≤ j ≤ N`) of the source is list index
`j - 1`. In a word `u ++ a :: v` the letter `a` is at position `j = u.length + 1` and
`N - j = v.length`; the gap of an `R` in `u ++ R :: v` is the number of `O` in `v`.
So positions never have to be subtracted.
-/

namespace DijkstraThree

/-- An entry of a word: a hole `O`, or one of the letters `L`, `R`. -/
inductive Sym : Type
  | O | L | R
  deriving DecidableEq, Repr

/-- `L` counts `1`, `R` counts `-1`, a hole counts `0`. -/
def Sym.sgn : Sym → ℤ
  | .O => 0
  | .L => 1
  | .R => -1

/-- The entry for a difference `d = x_j - x_{j-1}`: `1` is `L`, `-1` is `R`, `0` is a hole. -/
def symOf (d : ZMod 3) : Sym :=
  if d = 1 then .L else if d = -1 then .R else .O

/-- The word of a configuration: index `j` (from `0`) holds the entry for `x_{j+1} - x_j`. Its
length is `n - 1`. -/
def word {n : ℕ} (x : Config n) : List Sym :=
  (List.range (n - 1)).map fun j => symOf (cell x (j + 1) - cell x j)

/-- The number of letters (`L` or `R`) of a word. -/
def letters (w : List Sym) : ℕ := w.count .L + w.count .R

/-- `#L - #R`, in the integers. -/
def bal (w : List Sym) : ℤ := (w.map Sym.sgn).sum

/-- The source's `s = #L - #R (mod 3)`, as an integer in `{0, 1, 2}`. -/
def sMod (w : List Sym) : ℤ := bal w % 3

/-- `Pos`: the sum of `N - j` over the `L` minus the sum of `N - j` over the `R`, in the integers.
`N - j` is the number of entries after position `j`. -/
def wPos : List Sym → ℤ
  | [] => 0
  | a :: v => a.sgn * (v.length : ℤ) + wPos v

/-- The kinds of steps on words. -/
inductive Event : Type
  | move | A | B | C | D | E | F
  deriving DecidableEq, Repr

/-- `WStepE e W w w'`: the word `w` becomes `w'` by one event of kind `e` and weight `W`.
`sMod` is taken of the whole word before the step. The weights are those of Lemma 2:
`A` at `y` has `3(N-y)`, `C` at `y` has `-3(N-y-1)`, `B` has `2N-1`, `E` and `F` have `1`. -/
inductive WStepE : Event → ℤ → List Sym → List Sym → Prop
  | moveR (u v : List Sym) : WStepE .move 0 (u ++ .R :: .O :: v) (u ++ .O :: .R :: v)
  | moveL (u v : List Sym) : WStepE .move 0 (u ++ .O :: .L :: v) (u ++ .L :: .O :: v)
  | A (u v : List Sym) :
      WStepE .A (3 * ((v.length : ℤ) + 1)) (u ++ .L :: .L :: v) (u ++ .R :: .O :: v)
  | C (u v : List Sym) :
      WStepE .C (-3 * (v.length : ℤ)) (u ++ .R :: .R :: v) (u ++ .O :: .L :: v)
  | D (u v : List Sym) : WStepE .D 0 (u ++ .R :: .L :: v) (u ++ .O :: .O :: v)
  | B (v : List Sym) : WStepE .B (2 * (v.length : ℤ) + 1) (.L :: v) (.R :: v)
  | E (u : List Sym) (h : sMod (u ++ [.O]) = 0) : WStepE .E 1 (u ++ [.O]) (u ++ [.L])
  | F (u : List Sym) (h : sMod (u ++ [.R]) = 2) : WStepE .F 1 (u ++ [.R]) (u ++ [.L])

/-- One step on words, of any kind. -/
def WStep (w w' : List Sym) : Prop := ∃ e W, WStepE e W w w'

/-- `1` if the first entry is `L` (the bottom machine is enabled), else `0`. -/
def enFront : List Sym → ℕ
  | .L :: _ => 1
  | _ => 0

/-- The number of adjacent pairs `(a, b)` with `a = R` or `b = L`, that is, of enabled middle
machines. -/
def enMid : List Sym → ℕ
  | a :: b :: v => (if a = .R ∨ b = .L then 1 else 0) + enMid (b :: v)
  | _ => 0

/-- `1` if the last entry is a hole and `s = 0`, or is `R` and `s = 2` (the top machine is
enabled), else `0`. -/
def enTop (w : List Sym) : ℕ :=
  if (w.getLast? = some .O ∧ sMod w = 0) ∨ (w.getLast? = some .R ∧ sMod w = 2) then 1 else 0

/-- The number of enabled machines, read off the word. -/
def enCount (w : List Sym) : ℕ := enFront w + enMid w + enTop w

end DijkstraThree

end

-- from DijkstraThree/LowerBd/Defs.lean
section

/-!
# Explicit executions on words

Support for PROOF.md, Section 2. Words are written as blocks of equal entries. In every phase the
`L` that wait at the right end stay packed there; this is what makes "gap 0" possible in Phase 3.
-/

namespace DijkstraThree

/-- `k` holes. -/
abbrev Os (k : ℕ) : List Sym := List.replicate k .O

/-- `k` letters `L`. -/
abbrev Ls (k : ℕ) : List Sym := List.replicate k .L

/-- `k` letters `R`. -/
abbrev Rs (k : ℕ) : List Sym := List.replicate k .R

/-- Legitimacy read off the word, as in `legit_iff_word`: at most one letter, or two letters and
the word ends in `RL` or in `R`. -/
def LegitW (w : List Sym) : Prop :=
  letters w ≤ 1 ∨ (letters w = 2 ∧ ∃ u : List Sym, w = u ++ [.R, .L] ∨ w = u ++ [.R])

/-- `Exec W w w'`: the word `w` becomes `w'` by finitely many events of total weight `W`, each made
from a word that is not legitimate. The last word `w'` may be legitimate. -/
inductive Exec : ℤ → List Sym → List Sym → Prop
  | refl (w : List Sym) : Exec 0 w w
  | step {e : Event} {V W : ℤ} {w w' w'' : List Sym} (hw : ¬ LegitW w) (h : WStepE e V w w')
      (h' : Exec W w' w'') : Exec (V + W) w w''

/-- `Slide w w'`: `w` becomes `w'` by finitely many events `move`. Legitimacy is not looked at. -/
def Slide : List Sym → List Sym → Prop :=
  Relation.ReflTransGen fun w w' => WStepE .move 0 w w'

end DijkstraThree

end

-- from DijkstraThree/LowerBd/ExecTrans.lean
section

namespace DijkstraThree

/-- Executions can be put one after the other; the weights add. -/
theorem low_exec_trans {V W : ℤ} {w w' w'' : List Sym} (h : Exec V w w') (h' : Exec W w' w'') :
    Exec (V + W) w w'' := by
  induction h with
  | refl w => simpa using h'
  | step hw hs _ ih => rw [add_assoc]; exact .step hw hs (ih h')

end DijkstraThree

end

-- from DijkstraThree/Word/PosWeight.lean
section

namespace DijkstraThree

theorem bal_append (u w : List Sym) : bal (u ++ w) = bal u + bal w := by
  simp [bal]

theorem bal_cons (a : Sym) (w : List Sym) : bal (a :: w) = a.sgn + bal w := by
  simp [bal]

theorem bal_nil : bal [] = 0 := rfl

theorem wPos_append (u w : List Sym) :
    wPos (u ++ w) = wPos u + bal u * (w.length : ℤ) + wPos w := by
  induction u with
  | nil => simp [wPos, bal]
  | cons a u ih =>
    simp only [List.cons_append, wPos, ih, bal_cons, List.length_append]
    push_cast
    ring

/-- Lemma 2: in every step, `1 = (change of Pos) + weight`. -/
theorem pos_weight {e : Event} {W : ℤ} {w w' : List Sym} (h : WStepE e W w w') :
    1 = wPos w' - wPos w + W := by
  cases h <;> simp only [wPos_append, wPos, Sym.sgn, List.length_cons, List.length_nil] <;>
    push_cast <;> ring

end DijkstraThree

end

-- from DijkstraThree/Word/Step.lean
section

namespace DijkstraThree

/-- The entry of index `j` of the word of `x`. -/
def ent {n : ℕ} (x : Config n) (j : ℕ) : Sym := symOf (cell x (j + 1) - cell x j)

theorem word_eq {n : ℕ} (x : Config n) : word x = (List.range (n - 1)).map (ent x) := rfl

theorem cell_move {n : ℕ} (x : Config n) (i : Fin n) (j : ℕ) :
    cell (move x i) j = if j = i.val then newValue x i else cell x j := by
  unfold cell move
  by_cases hj : j < n
  · simp only [hj, dif_pos, Function.update_apply, Fin.ext_iff]
  · have : j ≠ i.val := by have := i.isLt; omega
    simp [hj, this]

theorem map_range_split (f : ℕ → Sym) (i k : ℕ) :
    (List.range (i + k)).map f = (List.range i).map f ++ (List.range k).map (fun j => f (i + j)) := by
  rw [List.range_add]; simp [Function.comp_def]

/-- The words before and after a move of the middle machine `i + 1`. -/
theorem word_mid {m : ℕ} (x : Config (m + 3)) (i : ℕ) (hi : i < m + 1) :
    ∃ u v : List Sym, u.length = i ∧
      word x = u ++ symOf (cell x (i + 1) - cell x i) ::
        symOf (cell x (i + 2) - cell x (i + 1)) :: v ∧
      word (move x ⟨i + 1, by omega⟩) = u ++ symOf (cell x (i + 1) + 1 - cell x i) ::
        symOf (cell x (i + 2) - (cell x (i + 1) + 1)) :: v := by
  obtain ⟨k, rfl⟩ : ∃ k, m = i + k := ⟨m - i, by omega⟩
  have hs : ∀ f : ℕ → Sym, (List.range (i + k + 3 - 1)).map f =
      (List.range i).map f ++ f i :: f (i + 1) :: (List.range k).map (fun j => f (i + (2 + j))) := by
    intro f
    rw [show i + k + 3 - 1 = i + (2 + k) by omega, map_range_split, map_range_split _ 2 k]
    simp [List.range_succ]
  have hnew : newValue x ⟨i + 1, by omega⟩ = cell x (i + 1) + 1 := by
    unfold newValue
    simp only
    rw [if_neg (by omega), if_neg (by omega)]
  refine ⟨(List.range i).map (ent x), (List.range k).map (fun j => ent x (i + (2 + j))),
    by simp, by rw [word_eq, hs]; rfl, ?_⟩
  rw [word_eq, hs]
  congr 1
  · apply List.map_congr_left
    intro j hj
    have hj := List.mem_range.1 hj
    unfold ent
    rw [cell_move, cell_move, if_neg (by simp only; omega), if_neg (by simp only; omega)]
  · congr 1
    · unfold ent
      rw [cell_move, cell_move, if_pos rfl, if_neg (by simp only; omega), hnew]
    · congr 1
      · unfold ent
        rw [cell_move, cell_move, if_neg (by simp only; omega), if_pos rfl, hnew]
      · apply List.map_congr_left
        intro j _
        unfold ent
        rw [cell_move, cell_move, if_neg (by simp only; omega), if_neg (by simp only; omega)]

/-- The words before and after a move of the bottom machine. -/
theorem word_bot {m : ℕ} (x : Config (m + 3)) :
    ∃ v : List Sym, word x = symOf (cell x 1 - cell x 0) :: v ∧
      word (move x ⟨0, by omega⟩) = symOf (cell x 1 - (cell x 0 - 1)) :: v := by
  have hs : ∀ f : ℕ → Sym, (List.range (m + 3 - 1)).map f =
      f 0 :: (List.range (m + 1)).map (fun j => f (1 + j)) := by
    intro f
    rw [show m + 3 - 1 = 1 + (m + 1) by omega, map_range_split]
    simp
  refine ⟨(List.range (m + 1)).map (fun j => ent x (1 + j)), by rw [word_eq, hs]; rfl, ?_⟩
  rw [word_eq, hs]
  congr 1
  apply List.map_congr_left
  intro j _
  unfold ent
  rw [cell_move, cell_move, if_neg (by simp only; omega), if_neg (by simp only; omega)]

/-- The words before and after a move of the top machine. -/
theorem word_top {m : ℕ} (x : Config (m + 3)) :
    ∃ u : List Sym, word x = u ++ [symOf (cell x (m + 2) - cell x (m + 1))] ∧
      word (move x ⟨m + 2, by omega⟩) = u ++ [.L] := by
  have hs : ∀ f : ℕ → Sym, (List.range (m + 3 - 1)).map f =
      (List.range (m + 1)).map f ++ [f (m + 1)] := by
    intro f
    rw [show m + 3 - 1 = (m + 1) + 1 by omega, List.range_succ]
    simp
  have hnew : newValue x ⟨m + 2, by omega⟩ = cell x (m + 1) + 1 := by
    unfold newValue
    simp only
    rw [if_neg (by omega), if_pos (by omega)]
    rfl
  refine ⟨(List.range (m + 1)).map (ent x), by rw [word_eq, hs]; rfl, ?_⟩
  rw [word_eq, hs]
  congr 1
  · apply List.map_congr_left
    intro j hj
    have hj := List.mem_range.1 hj
    unfold ent
    rw [cell_move, cell_move, if_neg (by simp only; omega), if_neg (by simp only; omega)]
  · unfold ent
    rw [cell_move, cell_move, if_pos rfl, if_neg (by simp only; omega), hnew, add_sub_cancel_left]
    rfl

theorem sgn_symOf (d : ZMod 3) : (((symOf d).sgn : ℤ) : ZMod 3) = d := by
  revert d; decide

/-- The balance of the word is `x_{n-1} - x_0` mod 3. -/
theorem bal_word {m : ℕ} (x : Config (m + 3)) :
    ((bal (word x) : ℤ) : ZMod 3) = cell x (m + 2) - cell x 0 := by
  have h : ∀ k : ℕ, ((bal ((List.range k).map (ent x)) : ℤ) : ZMod 3) = cell x k - cell x 0 := by
    intro k
    induction k with
    | zero => simp [bal]
    | succ k ih =>
      rw [List.range_succ, List.map_append, bal_append, Int.cast_add, ih, List.map_singleton,
        bal_cons, bal_nil, add_zero, ent, sgn_symOf]
      ring
  exact h (m + 2)

theorem sMod_eq_zero (w : List Sym) : sMod w = 0 ↔ ((bal w : ℤ) : ZMod 3) = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  unfold sMod
  push_cast
  omega

theorem sMod_eq_two (w : List Sym) : sMod w = 2 ↔ ((bal w : ℤ) : ZMod 3) = 2 := by
  have := ZMod.intCast_eq_intCast_iff_dvd_sub (bal w) 2 3
  push_cast at this
  rw [this]
  unfold sMod
  omega

theorem enabled_bot {m : ℕ} (x : Config (m + 3)) :
    Enabled x ⟨0, by omega⟩ ↔ symOf (cell x 1 - cell x 0) = .L := by
  unfold Enabled
  rw [if_pos rfl]
  generalize cell x 0 = p
  generalize cell x 1 = q
  revert p q; decide

theorem enabled_mid {m : ℕ} (x : Config (m + 3)) (i : ℕ) (hi : i < m + 1) :
    Enabled x ⟨i + 1, by omega⟩ ↔ symOf (cell x (i + 1) - cell x i) = .R ∨
      symOf (cell x (i + 2) - cell x (i + 1)) = .L := by
  unfold Enabled
  simp only
  rw [if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel]
  change _ ∨ _ = cell x (i + 2) ↔ _
  generalize cell x i = p
  generalize cell x (i + 1) = q
  generalize cell x (i + 2) = r
  revert p q r; decide

theorem enabled_top {m : ℕ} (x : Config (m + 3)) :
    Enabled x ⟨m + 2, by omega⟩ ↔
      (symOf (cell x (m + 2) - cell x (m + 1)) = .O ∧ sMod (word x) = 0) ∨
      (symOf (cell x (m + 2) - cell x (m + 1)) = .R ∧ sMod (word x) = 2) := by
  rw [sMod_eq_zero, sMod_eq_two, bal_word]
  unfold Enabled
  simp only
  rw [if_neg (by omega), if_pos (by omega)]
  change cell x (m + 1) = _ ∧ cell x (m + 2) ≠ cell x (m + 1) + 1 ↔ _
  generalize cell x 0 = p
  generalize cell x (m + 1) = q
  generalize cell x (m + 2) = r
  revert p q r; decide

/-- What a middle machine does to the two entries next to it. -/
theorem mid_syms : ∀ p q r : ZMod 3, symOf (q - p) = .R ∨ symOf (r - q) = .L →
    (symOf (q - p), symOf (r - q), symOf (q + 1 - p), symOf (r - (q + 1))) ∈
      [(Sym.R, Sym.O, Sym.O, Sym.R), (.O, .L, .L, .O), (.L, .L, .R, .O), (.R, .R, .O, .L),
        (.R, .L, .O, .O)] := by
  decide

theorem bot_syms : ∀ p q : ZMod 3, symOf (q - p) = .L → symOf (q - (p - 1)) = .R := by
  decide

/-- A step of the ring is a step on words. -/
theorem word_step {n : ℕ} (hn : 3 ≤ n) {x y : Config n} (h : Step x y) :
    WStep (word x) (word y) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  obtain ⟨⟨i, hi⟩, hen, rfl⟩ := h
  rcases i with _ | i
  · obtain ⟨v, h1, h2⟩ := word_bot x
    have hL := (enabled_bot x).1 hen
    rw [h1, h2, bot_syms _ _ hL, hL]
    exact ⟨_, _, .B v⟩
  · by_cases him : i < m + 1
    · obtain ⟨u, v, -, h1, h2⟩ := word_mid x i him
      have hs := mid_syms _ _ _ ((enabled_mid x i him).1 hen)
      rw [h1, h2]
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hs
      rcases hs with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ <;>
        rw [a, b, c, d]
      · exact ⟨_, _, .moveR u v⟩
      · exact ⟨_, _, .moveL u v⟩
      · exact ⟨_, _, .A u v⟩
      · exact ⟨_, _, .C u v⟩
      · exact ⟨_, _, .D u v⟩
    · obtain rfl : i = m + 1 := by omega
      obtain ⟨u, h1, h2⟩ := word_top x
      have ht := (enabled_top x).1 hen
      rw [h1] at ht
      rw [h1, h2]
      rcases ht with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a] at b ⊢
      · exact ⟨_, _, .E u b⟩
      · exact ⟨_, _, .F u b⟩

end DijkstraThree

end

-- from DijkstraThree/Word/Count.lean
section

namespace DijkstraThree

theorem enMid_map (m : ℕ) (f : ℕ → Sym) : enMid ((List.range (m + 1)).map f) =
    ∑ j ∈ Finset.range m, if f j = .R ∨ f (j + 1) = .L then 1 else 0 := by
  induction m generalizing f with
  | zero => simp [enMid]
  | succ m ih =>
    have h := ih (fun j => f (j + 1))
    rw [Finset.sum_range_succ', ← h, List.range_succ_eq_map, List.range_succ_eq_map]
    simp [enMid, Function.comp_def, add_comm]

/-- The number of enabled machines can be read off the word. -/
theorem card_enabled {n : ℕ} (hn : 3 ≤ n) (x : Config n) :
    (Finset.univ.filter fun i : Fin n => Enabled x i).card = enCount (word x) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have h0 : enFront (word x) = if Enabled x ⟨0, by omega⟩ then 1 else 0 := by
    obtain ⟨v, h, -⟩ := word_bot x
    simp only [enabled_bot, h]
    cases symOf (cell x 1 - cell x 0) <;> simp [enFront]
  have h2 : enTop (word x) = if Enabled x ⟨m + 2, by omega⟩ then 1 else 0 := by
    obtain ⟨u, h, -⟩ := word_top x
    have hl : (word x).getLast? = some (symOf (cell x (m + 2) - cell x (m + 1))) := by
      rw [h]; simp
    simp only [enabled_top, enTop, hl, Option.some.injEq]
  have h1 : enMid (word x) =
      ∑ i : Fin (m + 1), if Enabled x ⟨i.val + 1, by omega⟩ then 1 else 0 := by
    rw [word_eq, show m + 3 - 1 = (m + 1) + 1 by omega, enMid_map, ← Fin.sum_univ_eq_sum_range
      (fun j => if ent x j = .R ∨ ent x (j + 1) = .L then 1 else 0)]
    apply Finset.sum_congr rfl
    intro i _
    simp only [enabled_mid x i.val i.isLt]
    rfl
  rw [Finset.card_filter, Fin.sum_univ_succ, Fin.sum_univ_castSucc, enCount, h0, h1, h2]
  exact (add_assoc _ _ _).symm

end DijkstraThree

end

-- from DijkstraThree/Word/Legit.lean
section

namespace DijkstraThree

/-- The number of enabled machines below the top. -/
def enLow (w : List Sym) : ℕ := enFront w + enMid w

theorem enLow_O (w : List Sym) : enLow (.O :: w) = enLow w := by
  rcases w with _ | ⟨_ | _ | _, w⟩ <;> simp [enLow, enFront, enMid]

theorem enLow_L (w : List Sym) : enLow (.L :: w) = 1 + enLow w := by
  rcases w with _ | ⟨_ | _ | _, w⟩ <;> simp [enLow, enFront, enMid]

theorem enLow_RL (w : List Sym) : enLow (.R :: .L :: w) = 1 + enLow w := by
  rw [← enLow_L]; simp [enLow, enFront, enMid]

theorem enLow_RO (w : List Sym) : enLow (.R :: .O :: w) = 1 + enLow w := by
  rw [← enLow_O w]; simp [enLow, enFront, enMid]

theorem enLow_RR (w : List Sym) : enLow (.R :: .R :: w) = 1 + enLow (.R :: w) := by
  simp [enLow, enFront, enMid]

theorem enLow_nil : enLow [] = 0 := rfl

theorem enLow_R : enLow [.R] = 0 := rfl

/-- `k` holes. -/
abbrev holes (k : ℕ) : List Sym := List.replicate k .O

theorem enLow_holes (k : ℕ) (w : List Sym) : enLow (holes k ++ w) = enLow w := by
  induction k with
  | zero => rfl
  | succ k ih => rw [holes, List.replicate_succ, List.cons_append, enLow_O, ih]

theorem enLow_eq_zero (w : List Sym) (h : enLow w = 0) :
    ∃ k, w = holes k ∨ w = holes k ++ [.R] := by
  induction w with
  | nil => exact ⟨0, .inl rfl⟩
  | cons a w ih =>
    cases a with
    | O =>
      rw [enLow_O] at h
      obtain ⟨k, rfl | rfl⟩ := ih h
      · exact ⟨k + 1, .inl rfl⟩
      · exact ⟨k + 1, .inr rfl⟩
    | L => rw [enLow_L] at h; omega
    | R =>
      rcases w with _ | ⟨_ | _ | _, w⟩
      · exact ⟨0, .inr rfl⟩
      · rw [enLow_RO] at h; omega
      · rw [enLow_RL] at h; omega
      · rw [enLow_RR] at h; omega

theorem enLow_eq_one (w : List Sym) (h : enLow w = 1) :
    ∃ k t, w = holes k ++ t ∧ ((∃ z, enLow z = 0 ∧ (t = .L :: z ∨ t = .R :: .O :: z ∨
      t = .R :: .L :: z)) ∨ t = [.R, .R]) := by
  induction w with
  | nil => cases h
  | cons a w ih =>
    cases a with
    | O =>
      rw [enLow_O] at h
      obtain ⟨k, t, rfl, ht⟩ := ih h
      exact ⟨k + 1, t, rfl, ht⟩
    | L => rw [enLow_L] at h; exact ⟨0, _, rfl, .inl ⟨w, by omega, .inl rfl⟩⟩
    | R =>
      rcases w with _ | ⟨_ | _ | _, w⟩
      · cases h
      · rw [enLow_RO] at h; exact ⟨0, _, rfl, .inl ⟨w, by omega, .inr (.inl rfl)⟩⟩
      · rw [enLow_RL] at h; exact ⟨0, _, rfl, .inl ⟨w, by omega, .inr (.inr rfl)⟩⟩
      · rw [enLow_RR] at h
        obtain ⟨k, hk | hk⟩ := enLow_eq_zero (.R :: w) (by omega)
        · rcases k with _ | k <;> simp [holes, List.replicate_succ] at hk
        · rcases k with _ | k
          · simp [holes] at hk; subst hk; exact ⟨0, _, rfl, .inr rfl⟩
          · simp [holes, List.replicate_succ] at hk

theorem letters_append (u w : List Sym) : letters (u ++ w) = letters u + letters w := by
  simp only [letters, List.count_append]; omega

theorem letters_O (w : List Sym) : letters (.O :: w) = letters w := by simp [letters]
theorem letters_L (w : List Sym) : letters (.L :: w) = letters w + 1 := by
  simp [letters]; omega
theorem letters_R (w : List Sym) : letters (.R :: w) = letters w + 1 := by
  simp [letters]; omega
theorem letters_nil : letters [] = 0 := rfl
theorem letters_holes (k : ℕ) : letters (holes k) = 0 := by
  simp [letters, holes, List.count_replicate]
theorem bal_holes (k : ℕ) : bal (holes k) = 0 := by
  simp [bal, holes, Sym.sgn]

theorem letters_eq_zero (w : List Sym) (h : letters w = 0) : ∃ k, w = holes k := by
  induction w with
  | nil => exact ⟨0, rfl⟩
  | cons a w ih =>
    cases a with
    | O => rw [letters_O] at h; obtain ⟨k, rfl⟩ := ih h; exact ⟨k + 1, rfl⟩
    | L => rw [letters_L] at h; omega
    | R => rw [letters_R] at h; omega

theorem letters_eq_one (w : List Sym) (h : letters w = 1) :
    ∃ k l, w = holes k ++ .L :: holes l ∨ w = holes k ++ .R :: holes l := by
  induction w with
  | nil => cases h
  | cons a w ih =>
    cases a with
    | O =>
      rw [letters_O] at h
      obtain ⟨k, l, rfl | rfl⟩ := ih h
      · exact ⟨k + 1, l, .inl rfl⟩
      · exact ⟨k + 1, l, .inr rfl⟩
    | L =>
      rw [letters_L] at h; obtain ⟨l, rfl⟩ := letters_eq_zero w (by omega)
      exact ⟨0, l, .inl rfl⟩
    | R =>
      rw [letters_R] at h; obtain ⟨l, rfl⟩ := letters_eq_zero w (by omega)
      exact ⟨0, l, .inr rfl⟩

theorem holes_succ (k : ℕ) : holes (k + 1) = holes k ++ [.O] := List.replicate_succ'

/-- `enTop` of a word with a known last entry. -/
theorem enTop_snoc (u : List Sym) (a : Sym) : enTop (u ++ [a]) =
    if (a = .O ∧ (bal u + a.sgn) % 3 = 0) ∨ (a = .R ∧ (bal u + a.sgn) % 3 = 2) then 1 else 0 := by
  simp [enTop, sMod, bal_append, bal_cons, bal_nil]

theorem enCount_eq (w : List Sym) : enCount w = enLow w + enTop w := rfl

/-- If no machine below the top is enabled, then the top is. -/
theorem enTop_of_enLow (w : List Sym) (hw : w ≠ []) (h : enLow w = 0) :
    enTop w = 1 ∧ letters w ≤ 1 := by
  obtain ⟨k, rfl | rfl⟩ := enLow_eq_zero w h
  · rcases k with _ | k
    · exact absurd rfl hw
    · refine ⟨?_, by rw [letters_holes]; omega⟩
      rw [holes_succ, enTop_snoc, bal_holes]; rfl
  · refine ⟨by rw [enTop_snoc, bal_holes]; rfl, ?_⟩
    rw [letters_append, letters_holes, letters_R, letters_nil]

theorem enCount_eq_one (w : List Sym) (hw : w ≠ []) : enCount w = 1 ↔ letters w ≤ 1 ∨
    (letters w = 2 ∧ ∃ u : List Sym, w = u ++ [.R, .L] ∨ w = u ++ [.R]) := by
  rw [enCount_eq]
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos (enLow w) with h0 | h0
    · exact .inl (enTop_of_enLow w hw h0).2
    have ht : enTop w = 0 := by omega
    obtain ⟨k, t, rfl, ⟨z, hz, rfl | rfl | rfl⟩ | rfl⟩ := enLow_eq_one w (by omega)
    · obtain ⟨l, rfl | rfl⟩ := enLow_eq_zero z hz
      · left; simp [letters_append, letters_holes, letters_L]
      · right
        exact ⟨by simp [letters_append, letters_holes, letters_L, letters_R, letters_nil],
          holes k ++ .L :: holes l, .inr (by simp)⟩
    · obtain ⟨l, rfl | rfl⟩ := enLow_eq_zero z hz
      · left; simp [letters_append, letters_holes, letters_R, letters_O]
      · right
        exact ⟨by simp [letters_append, letters_holes, letters_O, letters_R, letters_nil],
          holes k ++ .R :: .O :: holes l, .inr (by simp)⟩
    · obtain ⟨l, rfl | rfl⟩ := enLow_eq_zero z hz
      · rcases l with _ | l
        · right
          exact ⟨by simp [letters_append, letters_holes, letters_L, letters_R, letters_nil],
            holes k, .inl rfl⟩
        · exfalso
          rw [holes_succ, show holes k ++ .R :: .L :: (holes l ++ [.O]) =
            (holes k ++ .R :: .L :: holes l) ++ [.O] by simp, enTop_snoc] at ht
          simp [bal_append, bal_cons, bal_holes, Sym.sgn] at ht
      · exfalso
        rw [show holes k ++ .R :: .L :: (holes l ++ [.R]) =
          (holes k ++ .R :: .L :: holes l) ++ [.R] by simp, enTop_snoc] at ht
        simp [bal_append, bal_cons, bal_holes, Sym.sgn] at ht
    · right
      exact ⟨by simp [letters_append, letters_holes, letters_R, letters_nil],
        holes k ++ [.R], .inr (by simp)⟩
  · have low0 : ∀ l, enLow (holes l) = 0 := fun l => by
      have := enLow_holes l []; rwa [List.append_nil] at this
    rintro (h | ⟨h, u, rfl | rfl⟩)
    · rcases Nat.eq_zero_or_pos (letters w) with h0 | h0
      · obtain ⟨k, rfl⟩ := letters_eq_zero w h0
        rw [(enTop_of_enLow _ hw (low0 k)).1, low0]
      · obtain ⟨k, l, rfl | rfl⟩ := letters_eq_one w (by omega)
        · rw [enLow_holes, enLow_L, low0]
          rcases l with _ | l
          · rw [show holes k ++ Sym.L :: holes 0 = holes k ++ [.L] from rfl, enTop_snoc]; simp
          · rw [holes_succ, show holes k ++ .L :: (holes l ++ [.O]) =
              (holes k ++ .L :: holes l) ++ [.O] by simp, enTop_snoc]
            simp [bal_append, bal_cons, bal_holes, Sym.sgn]
        · rcases l with _ | l
          · have h1 : enLow (holes k ++ .R :: holes 0) = 0 := by rw [enLow_holes]; rfl
            rw [(enTop_of_enLow _ hw h1).1, h1]
          · rw [enLow_holes, show Sym.R :: holes (l + 1) = .R :: .O :: holes l from rfl, enLow_RO,
              low0, show holes k ++ .R :: .O :: holes l = holes k ++ .R :: holes (l + 1) from rfl,
              holes_succ, show holes k ++ .R :: (holes l ++ [.O]) =
              (holes k ++ .R :: holes l) ++ [.O] by simp, enTop_snoc]
            simp [bal_append, bal_cons, bal_holes, Sym.sgn]
    · rw [letters_append, letters_R, letters_L, letters_nil] at h
      obtain ⟨k, rfl⟩ := letters_eq_zero u (by omega)
      rw [enLow_holes, enLow_RL, enLow_nil, show holes k ++ [.R, .L] = (holes k ++ [.R]) ++ [.L] by
        simp, enTop_snoc]
      simp
    · rw [letters_append, letters_R, letters_nil] at h
      obtain ⟨k, l, rfl | rfl⟩ := letters_eq_one u (by omega)
      · rw [enTop_snoc, List.append_assoc, enLow_holes, List.cons_append, enLow_L, enLow_holes,
          enLow_R]
        simp [bal_append, bal_cons, bal_holes, Sym.sgn]
      · have h1 : enLow (.R :: (holes l ++ [.R])) = 1 := by
          rcases l with _ | l
          · rfl
          · rw [show Sym.R :: (holes (l + 1) ++ [.R]) = .R :: .O :: (holes l ++ [.R]) from rfl,
              enLow_RO, enLow_holes, enLow_R]
        rw [enTop_snoc, List.append_assoc, enLow_holes, List.cons_append, h1]
        simp [bal_append, bal_cons, bal_holes, Sym.sgn]

theorem word_ne_nil {n : ℕ} (hn : 3 ≤ n) (x : Config n) : word x ≠ [] := by
  intro h
  have := congrArg List.length h
  simp [word] at this
  omega

/-- Lemma 1, sharpened to an equivalence: a configuration is legitimate exactly if its word has at
most one letter, or has two letters and ends in `RL` or in `R`. -/
theorem legit_iff_word {n : ℕ} (hn : 3 ≤ n) (x : Config n) :
    Legit x ↔ letters (word x) ≤ 1 ∨
      (letters (word x) = 2 ∧ ∃ u : List Sym, word x = u ++ [.R, .L] ∨ word x = u ++ [.R]) := by
  rw [← enCount_eq_one _ (word_ne_nil hn x), ← card_enabled hn, Finset.card_eq_one]
  constructor
  · rintro ⟨i, hi, hu⟩
    refine ⟨i, Finset.ext fun j => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨hu j, fun e => e ▸ hi⟩
  · rintro ⟨i, hi⟩
    have h : ∀ j, Enabled x j ↔ j = i := fun j => by
      have := Finset.ext_iff.1 hi j
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] using this
    exact ⟨i, (h i).2 rfl, fun j hj => (h j).1 hj⟩

end DijkstraThree

end

-- from DijkstraThree/LowerBd/Tools.lean
section

/-!
# Small tools for the explicit executions
-/

namespace DijkstraThree

theorem rep_comm (a : Sym) (k : ℕ) (v : List Sym) :
    List.replicate k a ++ a :: v = a :: (List.replicate k a ++ v) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [List.replicate_succ, List.cons_append, ih]

theorem letters_Os (k : ℕ) : letters (List.replicate k .O) = 0 := by
  simp [letters, List.count_replicate]

theorem letters_Ls (k : ℕ) : letters (List.replicate k .L) = k := by
  simp [letters, List.count_replicate]

theorem letters_Rs (k : ℕ) : letters (List.replicate k .R) = k := by
  simp [letters, List.count_replicate]

theorem not_legitW_three {w : List Sym} (h : 3 ≤ letters w) : ¬ LegitW w := by
  rintro (h' | ⟨h', -⟩) <;> omega

theorem not_legitW_noR {w : List Sym} (h : 2 ≤ letters w) (hR : Sym.R ∉ w) : ¬ LegitW w := by
  rintro (h' | ⟨-, u, rfl | rfl⟩)
  · omega
  · simp at hR
  · simp at hR

theorem not_legitW_O {w : List Sym} (h : 2 ≤ letters w) : ¬ LegitW (w ++ [.O]) := by
  rintro (h' | ⟨-, u, h' | h'⟩)
  · rw [letters_append] at h'; omega
  · have := congrArg List.getLast? h'; simp at this
  · have := congrArg List.getLast? h'; simp at this

theorem Exec.one {e : Event} {V : ℤ} {w w' : List Sym} (hw : ¬ LegitW w)
    (h : WStepE e V w w') : Exec V w w' := by
  simpa using Exec.step hw h (Exec.refl w')

/-- Change the way the weight and the words are written. -/
theorem Exec.cast {V W : ℤ} {w w' u u' : List Sym} (h : Exec V w w') (hV : V = W) (hw : w = u)
    (hw' : w' = u') : Exec W u u' := by
  subst hV hw hw'; exact h

theorem Slide.rfl' (w : List Sym) : Slide w w := Relation.ReflTransGen.refl

theorem Slide.one {w w' : List Sym} (h : WStepE .move 0 w w') : Slide w w' :=
  Relation.ReflTransGen.single h

theorem Slide.trans' {w w' w'' : List Sym} (h : Slide w w') (h' : Slide w' w'') : Slide w w'' :=
  Relation.ReflTransGen.trans h h'

theorem Slide.cast {w w' u u' : List Sym} (h : Slide w w') (hw : w = u) (hw' : w' = u') :
    Slide u u' := by
  subst hw hw'; exact h

end DijkstraThree

end

-- from DijkstraThree/LowerBd/SlideExec.lean
section

namespace DijkstraThree

theorem move_letters {w w' : List Sym} (h : WStepE .move 0 w w') : letters w' = letters w := by
  cases h <;> simp only [letters_append, letters_L, letters_R, letters_O]

theorem move_noR {w w' : List Sym} (h : WStepE .move 0 w w') (hR : Sym.R ∉ w) : Sym.R ∉ w' := by
  cases h <;> simp_all

theorem move_snoc {w w' : List Sym} (h : WStepE .move 0 w w') :
    WStepE .move 0 (w ++ [.O]) (w' ++ [.O]) := by
  cases h with
  | moveR u v => simpa using WStepE.moveR u (v ++ [.O])
  | moveL u v => simpa using WStepE.moveL u (v ++ [.O])

/-- Moves keep the letters, so a slide is an execution of weight 0 if the word has at least three
letters. Two letters are enough if there is no `R`, or if a hole stays at the right end. -/
theorem low_slide_exec {w w' : List Sym} (h : Slide w w') :
    (3 ≤ letters w → Exec 0 w w') ∧
    (2 ≤ letters w → Sym.R ∉ w → Exec 0 w w') ∧
    (2 ≤ letters w → Exec 0 (w ++ [.O]) (w' ++ [.O])) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨fun _ => .refl _, fun _ _ => .refl _, fun _ => .refl _⟩
  | head hs _ ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [move_letters hs] at h1 h2 h3
    refine ⟨fun h => ?_, fun h hR => ?_, fun h => ?_⟩
    · simpa using Exec.step (not_legitW_three h) hs (h1 h)
    · simpa using Exec.step (not_legitW_noR h hR) hs (h2 h (move_noR hs hR))
    · simpa using Exec.step (not_legitW_O h) (move_snoc hs) (h3 h)

end DijkstraThree

end

-- from DijkstraThree/LowerBd/SlideL.lean
section

namespace DijkstraThree

theorem slide_one_L (u v : List Sym) (q : ℕ) :
    Slide (u ++ Os q ++ .L :: v) (u ++ .L :: (Os q ++ v)) := by
  induction q generalizing u with
  | zero => exact (Slide.rfl' _).cast rfl (by (simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil, List.replicate_succ, List.replicate_zero, rep_comm, Nat.add_zero, Nat.zero_add]))
  | succ q ih =>
    exact ((ih (u ++ [.O])).trans' ((Slide.one (WStepE.moveL u (Os q ++ v))).cast
      (by (simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil, List.replicate_succ, List.replicate_zero, rep_comm, Nat.add_zero, Nat.zero_add])) rfl)).cast (by (simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil, List.replicate_succ, List.replicate_zero, rep_comm, Nat.add_zero, Nat.zero_add])) (by (simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil, List.replicate_succ, List.replicate_zero, rep_comm, Nat.add_zero, Nat.zero_add]))

/-- A block of `L` slides left over a block of holes, inside any word. -/
theorem low_slide_L (u v : List Sym) (q p : ℕ) :
    Slide (u ++ Os q ++ Ls p ++ v) (u ++ Ls p ++ Os q ++ v) := by
  induction p generalizing u with
  | zero => exact (Slide.rfl' _).cast rfl (by (simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil, List.replicate_succ, List.replicate_zero, rep_comm, Nat.add_zero, Nat.zero_add]))
  | succ p ih =>
    exact ((slide_one_L u (Ls p ++ v) q).trans' ((ih (u ++ [.L])).cast
      (by (simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil, List.replicate_succ, List.replicate_zero, rep_comm, Nat.add_zero, Nat.zero_add])) rfl)).cast (by (simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil, List.replicate_succ, List.replicate_zero, rep_comm, Nat.add_zero, Nat.zero_add])) (by (simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil, List.replicate_succ, List.replicate_zero, rep_comm, Nat.add_zero, Nat.zero_add]))

end DijkstraThree

end

-- from DijkstraThree/LowerBd/Phase1Step.lean
section

namespace DijkstraThree

/-- Phase 1, one item: the next two `L` move left to the block of `R`, then `A`. -/
theorem low_phase1_step (p i r : ℕ) :
    Exec (3 * ((i : ℤ) + r + 1))
      ([.L] ++ Rs p ++ Os i ++ Ls (r + 2))
      ([.L] ++ Rs (p + 1) ++ Os (i + 1) ++ Ls r) := by
  have h1 := (low_slide_exec (low_slide_L ([.L] ++ Rs p) (Ls r) i 2)).1 (by (simp only [letters_append, letters_L, letters_R, letters_O, letters_nil, letters_Os, letters_Ls, letters_Rs]; omega))
  have h2 := Exec.one (not_legitW_three (by (simp only [letters_append, letters_L, letters_R, letters_O, letters_nil, letters_Os, letters_Ls, letters_Rs]; omega))) (WStepE.A ([.L] ++ Rs p) (Os i ++ Ls r))
  refine (low_exec_trans h1 (h2.cast rfl (by (simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil, List.replicate_succ, List.replicate_zero, rep_comm, Nat.add_zero, Nat.zero_add])) rfl)).cast ?_ (by (simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil, List.replicate_succ, List.replicate_zero, rep_comm, Nat.add_zero, Nat.zero_add])) (by (simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil, List.replicate_succ, List.replicate_zero, rep_comm, Nat.add_zero, Nat.zero_add]))
  simp only [List.length_append, List.length_replicate]; push_cast; ring

end DijkstraThree

end

-- from DijkstraThree/LowerBd/Phase1.lean
section

namespace DijkstraThree

/-- Phase 1: `m` items. The source has `p = m = a`, `i = 0`, `r = b - 2a`. -/
theorem low_phase1 (m p i r : ℕ) :
    Exec (∑ j ∈ Finset.range m, 3 * ((i : ℤ) + 2 * m + r - j - 1))
      ([.L] ++ Rs p ++ Os i ++ Ls (2 * m + r))
      ([.L] ++ Rs (p + m) ++ Os (i + m) ++ Ls r) := by
  induction m generalizing p i with
  | zero => simpa using Exec.refl _
  | succ m ih =>
    have := low_exec_trans (low_phase1_step p i (2 * m + r)) (ih (p + 1) (i + 1))
    convert this using 1
    · rw [Finset.sum_range_succ', add_comm]
      congr 1
      · push_cast; ring
      · apply Finset.sum_congr rfl; intros; push_cast; ring
    · rw [show 2 * (m + 1) + r = 2 * m + r + 2 by omega]
    · rw [show p + 1 + m = p + (m + 1) by omega, show i + 1 + m = i + (m + 1) by omega]

end DijkstraThree

end

-- from DijkstraThree/LowerBd/SlideR.lean
section

namespace DijkstraThree

theorem slide_one_R (u v : List Sym) (q : ℕ) :
    Slide (u ++ .R :: (Os q ++ v)) (u ++ Os q ++ .R :: v) := by
  induction q generalizing u with
  | zero => exact (Slide.rfl' _).cast rfl (by (simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil, List.replicate_succ, List.replicate_zero, rep_comm, Nat.add_zero, Nat.zero_add]))
  | succ q ih =>
    exact ((Slide.one (WStepE.moveR u (Os q ++ v))).trans' ((ih (u ++ [.O])).cast
      (by (simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil, List.replicate_succ, List.replicate_zero, rep_comm, Nat.add_zero, Nat.zero_add])) rfl)).cast (by (simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil, List.replicate_succ, List.replicate_zero, rep_comm, Nat.add_zero, Nat.zero_add])) (by (simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil, List.replicate_succ, List.replicate_zero, rep_comm, Nat.add_zero, Nat.zero_add]))

/-- A block of `R` slides right over a block of holes, inside any word. -/
theorem low_slide_R (u v : List Sym) (p q : ℕ) :
    Slide (u ++ Rs p ++ Os q ++ v) (u ++ Os q ++ Rs p ++ v) := by
  induction p generalizing v with
  | zero => exact (Slide.rfl' _).cast rfl (by (simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil, List.replicate_succ, List.replicate_zero, rep_comm, Nat.add_zero, Nat.zero_add]))
  | succ p ih =>
    exact ((slide_one_R (u ++ Rs p) v q).trans' ((ih (.R :: v)).cast
      (by (simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil, List.replicate_succ, List.replicate_zero, rep_comm, Nat.add_zero, Nat.zero_add])) rfl)).cast (by (simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil, List.replicate_succ, List.replicate_zero, rep_comm, Nat.add_zero, Nat.zero_add])) (by (simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil, List.replicate_succ, List.replicate_zero, rep_comm, Nat.add_zero, Nat.zero_add]))

end DijkstraThree

end

-- from DijkstraThree/LowerBd/FrontBC.lean
section

namespace DijkstraThree

/-- Phase 2, half of item (2): `B` at the first letter, the new `R` moves next to the block of `R`,
`C` on the first two `R`, and the new `L` moves to position 1. -/
theorem low_front_bc (p q : ℕ) (v : List Sym) (hv : 2 ≤ q + letters v) :
    Exec (2 * ((p : ℤ) + q + 1 + v.length) + 1 - 3 * ((q : ℤ) + v.length))
      ([.L] ++ Os p ++ Rs (q + 1) ++ v)
      ([.L] ++ Os (p + 1) ++ Rs q ++ v) := by
  have h1 := Exec.one (not_legitW_three (by (simp only [letters_append, letters_L, letters_R, letters_O, letters_nil, letters_Os, letters_Ls, letters_Rs]; omega))) (WStepE.B (Os p ++ Rs (q + 1) ++ v))
  have h2 := (low_slide_exec (low_slide_R [] (Rs (q + 1) ++ v) 1 p)).1 (by (simp only [letters_append, letters_L, letters_R, letters_O, letters_nil, letters_Os, letters_Ls, letters_Rs]; omega))
  have h3 := Exec.one (not_legitW_three (by (simp only [letters_append, letters_L, letters_R, letters_O, letters_nil, letters_Os, letters_Ls, letters_Rs]; omega))) (WStepE.C (Os p) (Rs q ++ v))
  have h4 := (low_slide_exec (low_slide_L [] (Rs q ++ v) (p + 1) 1)).1 (by (simp only [letters_append, letters_L, letters_R, letters_O, letters_nil, letters_Os, letters_Ls, letters_Rs]; omega))
  refine (low_exec_trans (low_exec_trans (low_exec_trans h1 (h2.cast rfl (by (simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil, List.replicate_succ, List.replicate_zero, rep_comm, Nat.add_zero, Nat.zero_add])) rfl))
    (h3.cast rfl (by (simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil, List.replicate_succ, List.replicate_zero, rep_comm, Nat.add_zero, Nat.zero_add])) rfl)) (h4.cast rfl (by (simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil, List.replicate_succ, List.replicate_zero, rep_comm, Nat.add_zero, Nat.zero_add])) rfl)).cast ?_ (by (simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil, List.replicate_succ, List.replicate_zero, rep_comm, Nat.add_zero, Nat.zero_add])) (by (simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil, List.replicate_succ, List.replicate_zero, rep_comm, Nat.add_zero, Nat.zero_add]))
  simp only [List.length_append, List.length_replicate]; push_cast; ring

end DijkstraThree

end

-- from DijkstraThree/LowerBd/Phase2Round.lean
section

namespace DijkstraThree

theorem bal_Os (k : ℕ) : bal (List.replicate k .O) = 0 := by simp [bal, Sym.sgn]
theorem bal_Ls (k : ℕ) : bal (List.replicate k .L) = k := by simp [bal, Sym.sgn]
theorem bal_Rs (k : ℕ) : bal (List.replicate k .R) = -k := by simp [bal, Sym.sgn]

/-- Phase 2, one round, written with `N = p + 3m + c + 4`. The source's round `j` has `p = 2j`,
`m + 1 = a - j`, `c = b' + j`. The hypothesis `hs` is `s = 0`, needed for `E`. -/
theorem low_phase2_round (p m c : ℕ) (hc : 1 ≤ m + c) (hs : (c : ℤ) ≡ 2 * m + 1 [ZMOD 3]) :
    Exec (14 - 2 * ((p : ℤ) + 3 * m + c + 4) + 6 * p)
      ([.L] ++ Os p ++ Rs (2 * m + 2) ++ Os (m + 1) ++ Ls c)
      ([.L] ++ Os (p + 2) ++ Rs (2 * m) ++ Os m ++ Ls (c + 1)) := by
  have hd := hs.dvd
  have h1 := (low_slide_exec
    (low_slide_L ([.L] ++ Os p ++ Rs (2 * m + 2) ++ Os m) [] 1 c)).1 (by (simp only [letters_append, letters_L, letters_R, letters_O, letters_nil, letters_Os, letters_Ls, letters_Rs]; omega))
  have h2 := Exec.one (not_legitW_three (by (simp only [letters_append, letters_L, letters_R, letters_O, letters_nil, letters_Os, letters_Ls, letters_Rs]; omega)))
    (WStepE.E ([.L] ++ Os p ++ Rs (2 * m + 2) ++ Os m ++ Ls c) (by
      simp only [sMod, bal_append, bal_cons, bal_nil, bal_Os, bal_Ls, bal_Rs, Sym.sgn]
      push_cast; omega))
  have h3 := low_front_bc p (2 * m + 1) (Os m ++ Ls (c + 1)) (by (simp only [letters_append, letters_L, letters_R, letters_O, letters_nil, letters_Os, letters_Ls, letters_Rs]; omega))
  have h4 := low_front_bc (p + 1) (2 * m) (Os m ++ Ls (c + 1)) (by (simp only [letters_append, letters_L, letters_R, letters_O, letters_nil, letters_Os, letters_Ls, letters_Rs]; omega))
  refine (low_exec_trans (low_exec_trans (low_exec_trans h1 (h2.cast rfl (by (simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil, List.replicate_succ, List.replicate_zero, rep_comm, Nat.add_zero, Nat.zero_add])) rfl))
    (h3.cast rfl (by (simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil, List.replicate_succ, List.replicate_zero, rep_comm, Nat.add_zero, Nat.zero_add])) rfl)) (h4.cast rfl (by (simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil, List.replicate_succ, List.replicate_zero, rep_comm, Nat.add_zero, Nat.zero_add])) rfl)).cast ?_ (by (simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil, List.replicate_succ, List.replicate_zero, rep_comm, Nat.add_zero, Nat.zero_add])) (by (simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil, List.replicate_succ, List.replicate_zero, rep_comm, Nat.add_zero, Nat.zero_add]))
  simp only [List.length_append, List.length_replicate]; push_cast; ring

end DijkstraThree

end

-- from DijkstraThree/LowerBd/Phase2.lean
section

namespace DijkstraThree

/-- Phase 2: `m` rounds, with `N = p + 3m + c + 1`. The source has `p = 0`, `m = a`,
`c = b' = b - 2a`. -/
theorem low_phase2 (m p c : ℕ) (hc : 2 ≤ m + c) (hs : (c : ℤ) + 1 ≡ 2 * m [ZMOD 3]) :
    Exec (∑ j ∈ Finset.range m, (14 - 2 * ((p : ℤ) + 3 * m + c + 1) + 6 * p + 12 * j))
      ([.L] ++ Os p ++ Rs (2 * m) ++ Os m ++ Ls c)
      ([.L] ++ Os (p + 2 * m) ++ Ls (c + m)) := by
  induction m generalizing p c with
  | zero => simpa using Exec.refl _
  | succ m ih =>
    have hd := hs.dvd
    have := low_exec_trans (low_phase2_round p m c (by omega)
      (by rw [Int.modEq_iff_dvd]; push_cast at hd ⊢; omega))
      (ih (p + 2) (c + 1) (by omega) (by rw [Int.modEq_iff_dvd]; push_cast at hd ⊢; omega))
    have e : (∑ j ∈ Finset.range (m + 1),
        (14 - 2 * ((p : ℤ) + 3 * ((m + 1 : ℕ) : ℤ) + c + 1) + 6 * p + 12 * j))
        = (14 - 2 * ((p : ℤ) + 3 * m + c + 4) + 6 * p) + ∑ j ∈ Finset.range m,
          (14 - 2 * (((p + 2 : ℕ) : ℤ) + 3 * m + ((c + 1 : ℕ) : ℤ) + 1) + 6 * ((p + 2 : ℕ) : ℤ)
            + 12 * j) := by
      rw [Finset.sum_range_succ', add_comm]
      refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun j _ => ?_)
      · push_cast; ring
      · push_cast; ring
    rw [e, show p + 2 * (m + 1) = p + 2 + 2 * m by omega, show c + (m + 1) = c + 1 + m by omega,
      show 2 * (m + 1) = 2 * m + 2 by omega]
    exact this

end DijkstraThree

end

-- from DijkstraThree/LowerBd/Phase3Front.lean
section

namespace DijkstraThree

/-- Phase 3, items 1-4, for `k = r + 3` letters `L` and `N = h + r + 3`; `r = 0` is allowed. All `L`
but the first are packed at the right end. -/
theorem low_phase3_front (h r : ℕ) (hr : 3 ∣ r) :
    Exec (7 * ((h : ℤ) + r + 3) - 1 - 3 * ((r : ℤ) + 3))
      ([.L] ++ Os h ++ Ls (r + 2))
      ([.R] ++ Os (h + 1) ++ Ls (r + 1)) := by
  have h1 := (low_slide_exec (low_slide_L [.L] (Ls r) h 2)).1 (by (simp only [letters_append, letters_L, letters_R, letters_O, letters_nil, letters_Os, letters_Ls, letters_Rs]; omega))
  have h2 := Exec.one (not_legitW_three (by (simp only [letters_append, letters_L, letters_R, letters_O, letters_nil, letters_Os, letters_Ls, letters_Rs]; omega))) (WStepE.A [.L] (Os h ++ Ls r))
  have h3 : Exec 0 ([.L, .R] ++ Os h ++ Os 1 ++ Ls r) ([.L, .R] ++ Os h ++ Ls r ++ Os 1) := by
    rcases Nat.eq_zero_or_pos r with rfl | h0
    · exact (Exec.refl _).cast rfl rfl (by (simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil, List.replicate_succ, List.replicate_zero, rep_comm, Nat.add_zero, Nat.zero_add]))
    · exact ((low_slide_exec (low_slide_L ([.L, .R] ++ Os h) [] 1 r)).1 (by (simp only [letters_append, letters_L, letters_R, letters_O, letters_nil, letters_Os, letters_Ls, letters_Rs]; omega))).cast rfl
        (by (simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil, List.replicate_succ, List.replicate_zero, rep_comm, Nat.add_zero, Nat.zero_add])) (by (simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil, List.replicate_succ, List.replicate_zero, rep_comm, Nat.add_zero, Nat.zero_add]))
  have h4 := Exec.one (not_legitW_O (by (simp only [letters_append, letters_L, letters_R, letters_O, letters_nil, letters_Os, letters_Ls, letters_Rs]; omega))) (WStepE.E ([.L, .R] ++ Os h ++ Ls r) (by
      simp only [sMod, bal_append, bal_cons, bal_nil, bal_Os, bal_Ls, Sym.sgn]
      omega))
  have h5 := Exec.one (not_legitW_three (by (simp only [letters_append, letters_L, letters_R, letters_O, letters_nil, letters_Os, letters_Ls, letters_Rs]; omega))) (WStepE.B ([.R] ++ Os h ++ Ls (r + 1)))
  have h6 := (low_slide_exec (low_slide_R [] (Ls (r + 1)) 2 h)).1 (by (simp only [letters_append, letters_L, letters_R, letters_O, letters_nil, letters_Os, letters_Ls, letters_Rs]; omega))
  have h7 := Exec.one (not_legitW_three (by (simp only [letters_append, letters_L, letters_R, letters_O, letters_nil, letters_Os, letters_Ls, letters_Rs]; omega))) (WStepE.C (Os h) (Ls (r + 1)))
  have h8 := (low_slide_exec (low_slide_L [] (Ls (r + 1)) (h + 1) 1)).2.1 (by (simp only [letters_append, letters_L, letters_R, letters_O, letters_nil, letters_Os, letters_Ls, letters_Rs]; omega)) (by simp)
  have h9 := Exec.one (not_legitW_noR (by (simp only [letters_append, letters_L, letters_R, letters_O, letters_nil, letters_Os, letters_Ls, letters_Rs]; omega)) (by simp)) (WStepE.B (Os (h + 1) ++ Ls (r + 1)))
  have a1 := low_exec_trans h1 (h2.cast rfl (by (simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil, List.replicate_succ, List.replicate_zero, rep_comm, Nat.add_zero, Nat.zero_add])) rfl)
  have a2 := low_exec_trans a1 (h3.cast rfl (by (simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil, List.replicate_succ, List.replicate_zero, rep_comm, Nat.add_zero, Nat.zero_add])) rfl)
  have a3 := low_exec_trans a2 (h4.cast rfl (by (simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil, List.replicate_succ, List.replicate_zero, rep_comm, Nat.add_zero, Nat.zero_add])) rfl)
  have a4 := low_exec_trans a3 (h5.cast rfl (by (simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil, List.replicate_succ, List.replicate_zero, rep_comm, Nat.add_zero, Nat.zero_add])) rfl)
  have a5 := low_exec_trans a4 (h6.cast rfl (by (simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil, List.replicate_succ, List.replicate_zero, rep_comm, Nat.add_zero, Nat.zero_add])) rfl)
  have a6 := low_exec_trans a5 (h7.cast rfl (by (simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil, List.replicate_succ, List.replicate_zero, rep_comm, Nat.add_zero, Nat.zero_add])) rfl)
  have a7 := low_exec_trans a6 (h8.cast rfl (by (simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil, List.replicate_succ, List.replicate_zero, rep_comm, Nat.add_zero, Nat.zero_add])) rfl)
  refine (low_exec_trans a7 (h9.cast rfl (by (simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil, List.replicate_succ, List.replicate_zero, rep_comm, Nat.add_zero, Nat.zero_add])) rfl)).cast ?_ (by (simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil, List.replicate_succ, List.replicate_zero, rep_comm, Nat.add_zero, Nat.zero_add])) (by (simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil, List.replicate_succ, List.replicate_zero, rep_comm, Nat.add_zero, Nat.zero_add]))
  simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
  push_cast; ring

end DijkstraThree

end

-- from DijkstraThree/LowerBd/Phase3Back.lean
section

namespace DijkstraThree

/-- Phase 3, item 5, for `k = t + 6` and `N = h + t + 6`. -/
theorem low_phase3_back (h t : ℕ) :
    Exec (3 * ((h : ℤ) + t + 6) + 6 - 3 * ((t : ℤ) + 6))
      ([.R] ++ Os (h + 1) ++ Ls (t + 4))
      ([.L] ++ Os (h + 3) ++ Ls (t + 2)) := by
  have h1 := (low_slide_exec (low_slide_L [.R] (Ls (t + 2)) (h + 1) 2)).1 (by (simp only [letters_append, letters_L, letters_R, letters_O, letters_nil, letters_Os, letters_Ls, letters_Rs]; omega))
  have h2 := Exec.one (not_legitW_three (by (simp only [letters_append, letters_L, letters_R, letters_O, letters_nil, letters_Os, letters_Ls, letters_Rs]; omega))) (WStepE.A [.R] (Os (h + 1) ++ Ls (t + 2)))
  have h3 := (low_slide_exec (low_slide_R [] (Ls (t + 2)) 2 (h + 2))).1 (by (simp only [letters_append, letters_L, letters_R, letters_O, letters_nil, letters_Os, letters_Ls, letters_Rs]; omega))
  have h4 := Exec.one (not_legitW_three (by (simp only [letters_append, letters_L, letters_R, letters_O, letters_nil, letters_Os, letters_Ls, letters_Rs]; omega))) (WStepE.C (Os (h + 2)) (Ls (t + 2)))
  have h5 := (low_slide_exec (low_slide_L [] (Ls (t + 2)) (h + 3) 1)).1 (by (simp only [letters_append, letters_L, letters_R, letters_O, letters_nil, letters_Os, letters_Ls, letters_Rs]; omega))
  have a1 := low_exec_trans h1 (h2.cast rfl (by (simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil, List.replicate_succ, List.replicate_zero, rep_comm, Nat.add_zero, Nat.zero_add])) rfl)
  have a2 := low_exec_trans a1 (h3.cast rfl (by (simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil, List.replicate_succ, List.replicate_zero, rep_comm, Nat.add_zero, Nat.zero_add])) rfl)
  have a3 := low_exec_trans a2 (h4.cast rfl (by (simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil, List.replicate_succ, List.replicate_zero, rep_comm, Nat.add_zero, Nat.zero_add])) rfl)
  refine (low_exec_trans a3 (h5.cast rfl (by (simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil, List.replicate_succ, List.replicate_zero, rep_comm, Nat.add_zero, Nat.zero_add])) rfl)).cast ?_ (by (simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil, List.replicate_succ, List.replicate_zero, rep_comm, Nat.add_zero, Nat.zero_add])) (by (simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil, List.replicate_succ, List.replicate_zero, rep_comm, Nat.add_zero, Nat.zero_add]))
  simp only [List.length_append, List.length_replicate]; push_cast; ring

end DijkstraThree

end

-- from DijkstraThree/LowerBd/Phase3Last.lean
section

namespace DijkstraThree

/-- Phase 3, item 6 (`k = 3`), with `N = h + 3`. All words before the last are illegitimate, also
those with two letters. -/
theorem low_phase3_last (h : ℕ) :
    Exec (3 * ((h : ℤ) + 3) - 5)
      ([.R] ++ Os (h + 1) ++ [.L])
      (Os h ++ [.R, .O, .R]) := by
  have h1 := Exec.one (w := [.R] ++ Os h ++ .O :: .L :: []) (by
      rintro (h' | ⟨-, u, h' | h'⟩)
      · revert h'
        simp only [letters_append, letters_L, letters_R, letters_O, letters_nil, letters_Os]
        omega
      · have := (List.append_inj' h' rfl).2; simp at this
      · have h'' : ([.R] ++ Os h ++ [.O]) ++ [Sym.L] = u ++ [.R] := by rw [← h']; (simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil, List.replicate_succ, List.replicate_zero, rep_comm, Nat.add_zero, Nat.zero_add])
        have := (List.append_inj' h'' rfl).2; simp at this) (WStepE.moveL ([.R] ++ Os h) [])
  have h2 := Exec.one (not_legitW_O (by (simp only [letters_append, letters_L, letters_R, letters_O, letters_nil, letters_Os, letters_Ls, letters_Rs]; omega))) (WStepE.E ([.R] ++ Os h ++ [.L]) (by
      simp only [sMod, bal_append, bal_cons, bal_nil, bal_Os, Sym.sgn]
      omega))
  have h3 := (low_slide_exec (low_slide_L [.R] [] h 2)).1 (by (simp only [letters_append, letters_L, letters_R, letters_O, letters_nil, letters_Os, letters_Ls, letters_Rs]; omega))
  have h4 := Exec.one (not_legitW_three (by (simp only [letters_append, letters_L, letters_R, letters_O, letters_nil, letters_Os, letters_Ls, letters_Rs]; omega))) (WStepE.A [.R] (Os h))
  have h5 := (low_slide_exec (low_slide_R [] [] 2 h)).2.2 (by (simp only [letters_append, letters_L, letters_R, letters_O, letters_nil, letters_Os, letters_Ls, letters_Rs]; omega))
  have h6 := Exec.one (w := Os h ++ [.R] ++ .R :: .O :: [])
    (by
      rw [show Os h ++ [.R] ++ .R :: .O :: [] = (Os h ++ [.R] ++ [.R]) ++ [.O] by (simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil, List.replicate_succ, List.replicate_zero, rep_comm, Nat.add_zero, Nat.zero_add])]
      exact not_legitW_O (by (simp only [letters_append, letters_L, letters_R, letters_O, letters_nil, letters_Os, letters_Ls, letters_Rs]; omega)))
    (WStepE.moveR (Os h ++ [.R]) [])
  have a1 := low_exec_trans h1 (h2.cast rfl (by (simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil, List.replicate_succ, List.replicate_zero, rep_comm, Nat.add_zero, Nat.zero_add])) rfl)
  have a2 := low_exec_trans a1 (h3.cast rfl (by (simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil, List.replicate_succ, List.replicate_zero, rep_comm, Nat.add_zero, Nat.zero_add])) rfl)
  have a3 := low_exec_trans a2 (h4.cast rfl (by (simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil, List.replicate_succ, List.replicate_zero, rep_comm, Nat.add_zero, Nat.zero_add])) rfl)
  have a4 := low_exec_trans a3 (h5.cast rfl (by (simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil, List.replicate_succ, List.replicate_zero, rep_comm, Nat.add_zero, Nat.zero_add])) rfl)
  refine (low_exec_trans a4 (h6.cast rfl (by (simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil, List.replicate_succ, List.replicate_zero, rep_comm, Nat.add_zero, Nat.zero_add])) rfl)).cast ?_ (by (simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil, List.replicate_succ, List.replicate_zero, rep_comm, Nat.add_zero, Nat.zero_add])) (by (simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil, List.replicate_succ, List.replicate_zero, rep_comm, Nat.add_zero, Nat.zero_add]))
  simp only [List.length_replicate]; ring

end DijkstraThree

end

-- from DijkstraThree/LowerBd/Phase3.lean
section

namespace DijkstraThree

/-- Phase 3 for `k = 3K + 3, 3K, ..., 3`, with `N = h + 3K + 3`. The summand `i` is the value
`k = 3i + 6`; the last term is `k = 3`. -/
theorem low_phase3 (K h : ℕ) :
    Exec ((∑ i ∈ Finset.range K, (10 * ((h : ℤ) + 3 * K + 3) + 5 - 6 * (3 * i + 6)))
        + (10 * ((h : ℤ) + 3 * K + 3) - 15))
      ([.L] ++ Os h ++ Ls (3 * K + 2))
      (Os (h + 3 * K) ++ [.R, .O, .R]) := by
  induction K generalizing h with
  | zero =>
    have := low_exec_trans (low_phase3_front h 0 (by simp)) (low_phase3_last h)
    convert this using 1
    · simp; ring
    · simp
  | succ K ih =>
    have := low_exec_trans (low_exec_trans (low_phase3_front h (3 * K + 3) (by omega))
      (low_phase3_back h (3 * K))) (ih (h + 3))
    convert this using 1
    · rw [Finset.sum_range_succ]
      push_cast
      rw [show (h : ℤ) + 3 + 3 * K + 3 = h + 3 * (K + 1) + 3 by ring]
      ring
    · rw [show 3 * (K + 1) + 2 = 3 * K + 3 + 2 by omega]
    · rw [show h + 3 + 3 * K = h + 3 * (K + 1) by omega]

end DijkstraThree

end

-- from DijkstraThree/LowerBd/Pos.lean
section

namespace DijkstraThree

theorem wPos_Os (k : ℕ) : wPos (List.replicate k .O) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, wPos, ih, Sym.sgn]

theorem wPos_Ls (k : ℕ) : 2 * wPos (List.replicate k .L) = k * ((k : ℤ) - 1) := by
  induction k with
  | zero => simp [wPos]
  | succ k ih =>
    simp only [List.replicate_succ, wPos, mul_add, ih, Sym.sgn, List.length_replicate]
    push_cast; ring

theorem wPos_Rs (k : ℕ) : 2 * wPos (List.replicate k .R) = -(k * ((k : ℤ) - 1)) := by
  induction k with
  | zero => simp [wPos]
  | succ k ih =>
    simp only [List.replicate_succ, wPos, mul_add, ih, Sym.sgn, List.length_replicate]
    push_cast; ring

/-- `Pos` of the start word and of the end word. -/
theorem low_pos (a b h : ℕ) :
    2 * wPos ([.L] ++ Rs a ++ Ls b)
        = 2 * ((a : ℤ) + b) - (2 * a * b + a * (a - 1)) + b * (b - 1) ∧
      wPos (Os h ++ [.R, .O, .R]) = -2 := by
  constructor
  · have h1 := wPos_Ls b
    have h2 := wPos_Rs a
    simp only [wPos_append, bal_append, bal_cons, bal_nil, bal_Rs, wPos, Sym.sgn,
      List.length_replicate, List.length_nil]
    push_cast
    linear_combination h1 + h2
  · simp [wPos_append, wPos_Os, bal_Os, wPos, Sym.sgn]

end DijkstraThree

end

-- from DijkstraThree/LowerBd/Count.lean
section

namespace DijkstraThree

theorem sum_lin (m : ℕ) (f : ℕ → ℤ) (u v : ℤ) (hf : ∀ j : ℕ, f j = u + v * j) :
    2 * ∑ j ∈ Finset.range m, f j = 2 * m * u + v * (m * (m - 1)) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, mul_add, ih, hf]; push_cast; ring

/-- The count: `Pos(end) - Pos(start)` plus the weights of the three phases is `F(n,a)`, where
`n = 3a + c + 2`, `N = 3a + c + 1`, `b = 2a + c` and `N - 2a = 3K + 3`. `P` is `Pos(start)`. -/
theorem low_count (a c K : ℕ) (hK : a + c = 3 * K + 2) (P : ℤ)
    (hP : 2 * P = 2 * (3 * (a : ℤ) + c) - (2 * a * (2 * a + c) + a * (a - 1))
      + (2 * a + c) * (2 * a + c - 1)) :
    (((-2 - P
        + (∑ j ∈ Finset.range a, 3 * (2 * (a : ℤ) + c - j - 1))
        + (∑ j ∈ Finset.range a, (14 - 2 * (3 * (a : ℤ) + c + 1) + 12 * j))
        + (∑ i ∈ Finset.range K, (10 * (3 * (a : ℤ) + c + 1) + 5 - 6 * (3 * i + 6)))
        + (10 * (3 * (a : ℤ) + c + 1) - 15) : ℤ)) : ℚ)
      = F (3 * a + c + 2) (a : ℤ) := by
  have h1 := sum_lin a (fun j => 3 * (2 * (a : ℤ) + c - j - 1)) (3 * (2 * a + c - 1)) (-3)
    (fun j => by ring)
  have h2 := sum_lin a (fun j => 14 - 2 * (3 * (a : ℤ) + c + 1) + 12 * j)
    (14 - 2 * (3 * (a : ℤ) + c + 1)) 12 (fun j => by ring)
  have h3 := sum_lin K (fun i => 10 * (3 * (a : ℤ) + c + 1) + 5 - 6 * (3 * i + 6))
    (10 * (3 * (a : ℤ) + c + 1) - 31) (-18) (fun j => by ring)
  generalize (∑ j ∈ Finset.range a, 3 * (2 * (a : ℤ) + c - j - 1)) = S1 at *
  generalize (∑ j ∈ Finset.range a, (14 - 2 * (3 * (a : ℤ) + c + 1) + 12 * j)) = S2 at *
  generalize (∑ i ∈ Finset.range K, (10 * (3 * (a : ℤ) + c + 1) + 5 - 6 * (3 * i + 6))) = S3 at *
  have hc : (c : ℚ) = 3 * K + 2 - a := by
    have : (a : ℚ) + c = 3 * K + 2 := by exact_mod_cast hK
    linear_combination this
  have q0 := congrArg (Int.cast : ℤ → ℚ) hP
  have q1 := congrArg (Int.cast : ℤ → ℚ) h1
  have q2 := congrArg (Int.cast : ℤ → ℚ) h2
  have q3 := congrArg (Int.cast : ℤ → ℚ) h3
  push_cast at q0 q1 q2 q3
  unfold F
  push_cast
  rw [hc] at *
  linear_combination (q1 + q2 + q3 - q0) / 2

end DijkstraThree

end

-- from DijkstraThree/Word/Lift.lean
section

namespace DijkstraThree

theorem lift_mid {m : ℕ} (x : Config (m + 3)) {u v : List Sym} {a b a' b' : Sym}
    (hw : word x = u ++ a :: b :: v) (hab : a = .R ∨ b = .L)
    (hs : ∀ p q r : ZMod 3, symOf (q - p) = a → symOf (r - q) = b →
      symOf (q + 1 - p) = a' ∧ symOf (r - (q + 1)) = b') :
    ∃ y : Config (m + 3), Step x y ∧ word y = u ++ a' :: b' :: v := by
  have hl := congrArg List.length hw
  simp only [word, List.length_map, List.length_range, List.length_append, List.length_cons] at hl
  have hi : u.length < m + 1 := by omega
  obtain ⟨u', v', hu, h1, h2⟩ := word_mid x u.length hi
  rw [hw] at h1
  obtain ⟨rfl, h3⟩ := List.append_inj h1 hu.symm
  simp only [List.cons.injEq] at h3
  obtain ⟨ha, hb, rfl⟩ := h3
  obtain ⟨ha', hb'⟩ := hs _ _ _ ha.symm hb.symm
  refine ⟨_, ⟨⟨u.length + 1, by omega⟩, (enabled_mid x _ hi).2 ?_, rfl⟩, ?_⟩
  · rw [← ha, ← hb]; exact hab
  · rw [h2, ha', hb']

theorem lift_top {m : ℕ} (x : Config (m + 3)) {u : List Sym} {a : Sym}
    (hw : word x = u ++ [a])
    (ha : a = .O ∧ sMod (word x) = 0 ∨ a = .R ∧ sMod (word x) = 2) :
    ∃ y : Config (m + 3), Step x y ∧ word y = u ++ [.L] := by
  obtain ⟨u', h1, h2⟩ := word_top x
  rw [hw] at h1
  obtain ⟨rfl, h3⟩ := List.append_inj' h1 rfl
  simp only [List.cons.injEq, and_true] at h3
  exact ⟨_, ⟨⟨m + 2, by omega⟩, (enabled_top x).2 (by rw [← h3]; exact ha), rfl⟩, h2⟩

/-- Every step on the word of `x` comes from a step of the ring from `x`. -/
theorem word_lift {n : ℕ} (hn : 3 ≤ n) {x : Config n} {w' : List Sym} (h : WStep (word x) w') :
    ∃ y : Config n, Step x y ∧ word y = w' := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  obtain ⟨e, W, h⟩ := h
  generalize hw : word x = w at h
  cases h with
  | moveR u v => exact lift_mid x hw (by decide) (by decide)
  | moveL u v => exact lift_mid x hw (by decide) (by decide)
  | A u v => exact lift_mid x hw (by decide) (by decide)
  | C u v => exact lift_mid x hw (by decide) (by decide)
  | D u v => exact lift_mid x hw (by decide) (by decide)
  | B v =>
    obtain ⟨v', h1, h2⟩ := word_bot x
    rw [hw] at h1
    simp only [List.cons.injEq] at h1
    obtain ⟨ha, rfl⟩ := h1
    exact ⟨_, ⟨⟨0, by omega⟩, (enabled_bot x).2 ha.symm, rfl⟩, by rw [h2, bot_syms _ _ ha.symm]⟩
  | E u h => exact lift_top x hw (.inl ⟨rfl, hw ▸ h⟩)
  | F u h => exact lift_top x hw (.inr ⟨rfl, hw ▸ h⟩)

end DijkstraThree

end

-- from DijkstraThree/LowerBd/ExecRun.lean
section

namespace DijkstraThree

/-- An execution on words is a run of the ring from any configuration with the start word, and its
number of steps is `(change of Pos) + weight`. -/
theorem low_exec_run {n : ℕ} (hn : 3 ≤ n) {W : ℤ} {w w' : List Sym} (h : Exec W w w')
    (x : Config n) (hx : word x = w) :
    ∃ (k : ℕ) (X : ℕ → Config n), IsRun k X ∧ X 0 = x ∧ word (X k) = w' ∧
      (k : ℤ) = wPos w' - wPos w + W := by
  induction h generalizing x with
  | refl w => exact ⟨0, fun _ => x, fun t ht => absurd ht (Nat.not_lt_zero t), rfl, hx, by simp⟩
  | step hw hs _ ih =>
    subst hx
    obtain ⟨y, hxy, hy⟩ := word_lift hn ⟨_, _, hs⟩
    obtain ⟨k, X, hX, h0, hk, hc⟩ := ih y hy
    refine ⟨k + 1, fun t => Nat.casesOn t x X, ?_, rfl, hk, ?_⟩
    · intro t ht
      cases t with
      | zero => exact ⟨fun hl => hw ((legit_iff_word hn x).1 hl), by simpa [h0] using hxy⟩
      | succ t => exact hX t (by omega)
    · have := pos_weight hs
      push_cast
      linarith

end DijkstraThree

end

-- from DijkstraThree/Word/Surj.lean
section

namespace DijkstraThree

theorem symOf_sgn (a : Sym) : symOf ((a.sgn : ℤ) : ZMod 3) = a := by
  cases a <;> decide

/-- Every list of length `n - 1` is the word of a configuration. -/
theorem word_surj {n : ℕ} (w : List Sym) (hw : w.length + 1 = n) :
    ∃ x : Config n, word x = w := by
  subst hw
  refine ⟨fun i => ((bal (w.take i.val) : ℤ) : ZMod 3), ?_⟩
  apply List.ext_getElem
  · simp [word]
  · intro j h1 h2
    have e : bal (w.take (j + 1)) = bal (w.take j) + (w[j]).sgn := by
      rw [List.take_add_one, List.getElem?_eq_getElem h2, bal_append]
      simp [bal]
    simp only [word, List.getElem_map, List.getElem_range, cell]
    rw [dif_pos (by omega), dif_pos (by omega), e]
    push_cast
    rw [add_sub_cancel_left, symOf_sgn]

end DijkstraThree

end

-- from DijkstraThree/LowerBd/Run.lean
section

namespace DijkstraThree

/-- Section 2: every admissible `a` gives a run of exactly `F(n,a)` steps. -/
theorem low_run (n : ℕ) (hn : 9 ≤ n) (a : ℤ) (ha : a ∈ admissible n) :
    ∃ (k : ℕ) (X : ℕ → Config n), IsRun k X ∧ (k : ℚ) = F n a := by
  obtain ⟨h0, h1, h2⟩ := ha
  lift a to ℕ using h0
  have h2' := h2.dvd
  obtain ⟨c, rfl⟩ : ∃ c, n = 3 * a + c + 2 := ⟨n - 3 * a - 2, by omega⟩
  obtain ⟨K, hK⟩ : ∃ K, a + c = 3 * K + 2 := ⟨(a + c) / 3, by push_cast at h2'; omega⟩
  have p1 := low_phase1 a a 0 c
  have p2 := low_phase2 a 0 c (by omega) (by rw [Int.modEq_iff_dvd]; push_cast at h2' ⊢; omega)
  have p3 := low_phase3 K (2 * a)
  have e1 : [Sym.L] ++ Rs (a + a) ++ Os (0 + a) ++ Ls c
      = [.L] ++ Os 0 ++ Rs (2 * a) ++ Os a ++ Ls c := by simp [two_mul]
  have e2 : [Sym.L] ++ Os (0 + 2 * a) ++ Ls (c + a) = [.L] ++ Os (2 * a) ++ Ls (3 * K + 2) := by
    rw [show c + a = 3 * K + 2 by omega, zero_add]
  rw [e1] at p1
  rw [e2] at p2
  have E := low_exec_trans (low_exec_trans p1 p2) p3
  obtain ⟨x, hx⟩ := word_surj (n := 3 * a + c + 2) ([.L] ++ Rs a ++ Os 0 ++ Ls (2 * a + c))
    (by simp; omega)
  obtain ⟨k, X, hX, -, -, hk⟩ := low_exec_run (by omega) E x hx
  refine ⟨k, X, hX, ?_⟩
  have hp := low_pos a (2 * a + c) (2 * a + 3 * K)
  have e0 : [Sym.L] ++ Rs a ++ Os 0 ++ Ls (2 * a + c) = [.L] ++ Rs a ++ Ls (2 * a + c) := by simp
  rw [e0, hp.2] at hk
  rw [← low_count a c K hK (wPos ([.L] ++ Rs a ++ Ls (2 * a + c))) (by have := hp.1; push_cast at this; linarith)]
  have hK' : (a : ℤ) + c = 3 * K + 2 := by exact_mod_cast hK
  have hN : (2 * (a : ℤ) + 3 * K + 3) = 3 * a + c + 1 := by linarith
  have : (k : ℤ) = _ := hk
  rw [← Int.cast_natCast k, this]
  congr 1
  push_cast
  rw [hN]
  simp only [zero_add, add_zero]
  ring

end DijkstraThree

end

-- from DijkstraThree/LowerBd/IsLExists.lean
section

namespace DijkstraThree

/-- The maximum `L(n)` exists for `n ≥ 9`: there are finitely many admissible `a`, and at least
one. -/
theorem low_isL_exists (n : ℕ) (hn : 9 ≤ n) : ∃ l : ℚ, IsL n l := by
  have hf : (admissible n).Finite := (Set.finite_Icc (0 : ℤ) n).subset fun a ha =>
    ⟨ha.1, by have := ha.1; have := ha.2.1; omega⟩
  have hne : (admissible n).Nonempty :=
    ⟨(2 * ((n : ℤ) - 1)) % 3, by omega, by omega, by unfold Int.ModEq; omega⟩
  obtain ⟨a, ha, hm⟩ := Set.exists_max_image _ (F n) hf hne
  exact ⟨F n a, ⟨a, ha, rfl⟩, by rintro _ ⟨b, hb, rfl⟩; exact hm b hb⟩

end DijkstraThree

end

-- from DijkstraThree/Proofs/Lower.lean
namespace DijkstraThree

end DijkstraThree

open DijkstraThree in
theorem solution (n : ℕ) (hn : 9 ≤ n) :
    ∃ l : ℚ, IsL n l ∧ ∃ (k : ℕ) (x : ℕ → Config n), IsRun k x ∧ l ≤ (k : ℚ) := by
  obtain ⟨l, hl⟩ := low_isL_exists n hn
  obtain ⟨a, ha, rfl⟩ := hl.1
  obtain ⟨k, X, h, hk⟩ := low_run n hn a ha
  exact ⟨_, hl, k, X, h, hk.ge⟩
