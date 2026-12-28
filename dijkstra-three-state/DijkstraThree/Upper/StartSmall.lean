import DijkstraThree.Upper.StartLe
import DijkstraThree.Upper.StartCheck
import DijkstraThree.Upper.StartOkSpec
import DijkstraThree.Upper.AStar

namespace DijkstraThree.Up

/-- The start for `9 ≤ n ≤ 70` outside the seven exceptional `n`: `Ψ < L(n) + 1`. -/
theorem up_start_small (n : ℕ) (hn : 9 ≤ n) (hn' : n ≤ 70) (hne : n ∉ [10, 11, 13, 16, 19, 22, 25])
    (l : ℚ) (hl : IsL n l) (w : List Sym) (hw : w.length + 1 = n) (h2 : 2 ≤ letters w) :
    Psi (Pot.F (betaOf n) ((n : ℤ) - 1)) w < l + 1 := by
  have hs := up_startOk_spec n (up_start_check n (by simp; omega) hn hne)
  have h1 : F n (aStar n) ≤ l := hl.2 ⟨_, up_aStar_adm n hn hn', rfl⟩
  have hN : (w.length : ℤ) = (n : ℤ) - 1 := by omega
  rcases up_start_le (betaOf n) w (by omega) h2 with h | ⟨τ, A, ho, h⟩
  · rw [hN] at h; linarith [hs.1]
  · rw [hN] at ho h
    obtain ⟨a, b, c⟩ := hs.2 τ A ho
    rcases h with h | h | h <;> linarith

end DijkstraThree.Up
