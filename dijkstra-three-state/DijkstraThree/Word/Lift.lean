import DijkstraThree.Word.Step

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
