/-
# Q-RM-K.4 — proof

Written proof: `RM-K/FINDINGS.md#R1.1`, (M) and (L). For `k ≥ 2` and a k-tuple `H`, the colours
`0` and `1` alone form the two-colour graph `H_σ` of `RhoMinLean` after relabelling the vertices by
their position on path `0`: the vertex at position `x` on path `0` is `(H 0).symm x`, and its
position on path `1` is `σ x` with `σ = H 1 * (H 0)⁻¹`. A PC path of `H_σ` (colours alternating
between `0` and `1`) maps to a PC path of `H`, so `ρ(σ) ≤ rhoK H`, and Theorem LOG
(`RhoMin.lower_bound`, imported) gives `n + 1 ≤ 2 ^ rhoK H` for every `H`, hence for the minimiser.
-/
import RhoMinK.Rows.Q_RM_K_4.Stmt
import RhoMinLean.Main

namespace RhoMinK

variable {k n : ℕ}

/-- Every PC path gives a lower bound on `rhoK`. -/
theorem le_rhoK {H : Fin k → Equiv.Perm (Fin n)} {l : List (Fin n)} (h : IsKPC H l) :
    l.length ≤ rhoK H := by
  refine Nat.le_findGreatest ?_ ⟨l.get, ?_⟩
  · simpa using h.1.length_le_card
  · rwa [List.ofFn_get]

/-- The colour of `Fin k` (`k ≥ 2`) standing for the two-colour colour `c`
(`false` = P ↦ colour `0`, `true` = V ↦ colour `1`). -/
def col (hk : 2 ≤ k) : Bool → Fin k
  | false => ⟨0, by omega⟩
  | true => ⟨1, by omega⟩

theorem col_ne (hk : 2 ≤ k) (c : Bool) : col hk (!c) ≠ col hk c := by
  cases c <;> simp [col, Fin.ext_iff]

/-- The two-colour permutation read off colours `0` and `1` of `H`. -/
def sig (hk : 2 ≤ k) (H : Fin k → Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  H (col hk true) * (H (col hk false))⁻¹

/-- An edge of colour `c` of `H_σ` is, after relabelling, an edge of colour `col c` of `H`. -/
theorem adj_map (hk : 2 ≤ k) (H : Fin k → Equiv.Perm (Fin n)) (c : Bool) (x y : Fin n)
    (h : RhoMin.Adj (sig hk H) c x y) :
    KAdj H (col hk c) ((H (col hk false)).symm x) ((H (col hk false)).symm y) := by
  cases c
  · simpa [RhoMin.Adj, RhoMin.PAdj, KAdj] using h
  · simpa [RhoMin.Adj, RhoMin.VAdj, KAdj, sig, Equiv.Perm.mul_apply, Equiv.Perm.inv_def] using h

/-- An alternating walk of `H_σ` maps to a `KAlt` walk of `H`. -/
theorem alt_map (hk : 2 ≤ k) (H : Fin k → Equiv.Perm (Fin n)) :
    ∀ (l : List (Fin n)) (c : Bool) (p : Option (Fin k)), p ≠ some (col hk c) →
      RhoMin.Alt (sig hk H) c l → KAlt H p (l.map (H (col hk false)).symm)
  | [], _, _, _, _ => trivial
  | [_], _, _, _, _ => trivial
  | x :: y :: l, c, p, hp, h => by
    refine ⟨col hk c, hp, adj_map hk H c x y h.1, ?_⟩
    have := alt_map hk H (y :: l) (!c) (some (col hk c))
      (by simpa using (col_ne hk c).symm) h.2
    simpa using this

/-- Monotonicity (M) for the pair of colours `0, 1`: `ρ(σ) ≤ ρ(H)`. -/
theorem rho_sig_le (hk : 2 ≤ k) (H : Fin k → Equiv.Perm (Fin n)) :
    RhoMin.rho (sig hk H) ≤ rhoK H := by
  obtain ⟨l, ⟨hnd, c, ha⟩, hlen⟩ := RhoMin.exists_rho (sig hk H)
  have hK : IsKPC H (l.map (H (col hk false)).symm) :=
    ⟨hnd.map (H (col hk false)).symm.injective, alt_map hk H l c none (by simp) ha⟩
  simpa [hlen] using le_rhoK hK

theorem q_rm_k_4 : Stmt_Q_RM_K_4 := by
  intro k n hk hn
  obtain ⟨H, -, hH⟩ :=
    Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := Fin k → Equiv.Perm (Fin n))) rhoK
  rw [rhoMinK, hH]
  exact (RhoMin.lower_bound hn (sig hk H)).trans
    (Nat.pow_le_pow_right (by norm_num) (rho_sig_le hk H))

end RhoMinK
