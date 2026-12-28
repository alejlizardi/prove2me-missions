import DijkstraThree.Word.PosWeight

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
