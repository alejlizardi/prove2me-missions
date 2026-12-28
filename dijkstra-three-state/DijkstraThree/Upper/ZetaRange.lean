import DijkstraThree.Upper.Counts

namespace DijkstraThree.Up

/-- Range of `ζ2` over the marks, and the numbers `(τ,q,h)` of a word with at least two letters. -/
theorem up_zeta_range (w : List Sym) :
    (∀ ζ2 : ℤ, IsZeta w ζ2 → Zr (tauW w) (nR w) (nO w) ζ2) ∧
      (2 ≤ letters w → IsSt w.length (tauW w) (nR w) (nO w)) := by
  have ht : 0 ≤ tauW w := by
    unfold tauW tau
    cases fst w <;> rcases s3 w with h | h | h <;> simp [h]
  constructor
  · obtain ⟨a, b, c⟩ := nn w
    rintro ζ (rfl | ⟨i, z, hm, rfl⟩)
    · refine ⟨?_, ?_, ?_⟩ <;> omega
    · have := markr_bd hm
      refine ⟨?_, ?_, ?_⟩ <;> omega
  · intro h2
    obtain ⟨h, a, b, c, t0, t3, hs⟩ := up_counts w (by omega)
    have hp : 1 ≤ nL w + nR w := by
      have h3 := len_eq w
      unfold letters at h2; unfold nO at h; omega
    refine ⟨t0, t3, b, c, by omega, by omega, ?_⟩
    unfold tauW tau
    rcases hs with ⟨hx, hs⟩ | ⟨hx, hs⟩ <;> rcases s3 w with h | h | h <;> simp only [hx, h] <;>
      norm_num <;> omega

end DijkstraThree.Up
