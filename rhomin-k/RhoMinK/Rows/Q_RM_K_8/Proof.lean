/-
# Q-RM-K.8 — proof: Theorem ALL-K, with Proposition PHI, the gadgets D_k and Proposition T_k

Written proof: `Rho_Min_Lower_Bound/RM-K/FINDINGS.md`, R2.9 (with Lemmas INT, SER, DOOR, NEST of R2.2
read with g = |D_k|). Files:
* `Support/NPath` — PC paths on lists: reversal, recolouring of chains (`recol`), crossing a block
  attached at two corners (`cross`, Lemma INT), pair facts.
* `Rows/Q_RM_K_8/Blocks` — substitution D[B] and series B₁·B₂: their paths, blocks, edges.
* `Rows/Q_RM_K_8/Bounds` — Lemma SER (`ser_cp`, `ser_L`, `ser_rho`), Lemma DOOR_k (`door_cp`,
  `door_c`, from the projection `door_proj` and (G3) of D), Lemma NEST_k (`nest_L`, `nest_rho`, from
  Lemma B `block_count` of Support/GPath).
* `Rows/Q_RM_K_8/Phi` — Proposition PHI: Φ(D) is a block (`phi_isBlock`), (G1) `phi_G1`,
  (G2) `phi_G2`, (G3) `phi_G3` (Step 1 `hδ`, Step 2 `step2` with `recol` and (G3) of D′, Step 3 the
  projection `galt_proj` to D° with `recol` and (G3) of D°).
* `Rows/Q_RM_K_8/Dk` — `phi_door` (PHI), D₂ (G3 by a kernel-checked enumeration `D2_check`),
  `doorK_door` (D_k).
* `Rows/Q_RM_K_8/Tk` — Proposition T_k (`tk`), Theorem ALL-K (`allk`: members of 𝒯_k of every
  size, a tripled path in series, a block as `Fin n` permutations).
The floor is NGT-L1, imported as the theorem `q_rm_k_4`. No axiom declared; finite checks by kernel `decide` only.
-/
import RhoMinK.Rows.Q_RM_K_8.Stmt
import RhoMinK.Rows.Q_RM_K_8.Dk
import RhoMinK.Rows.Q_RM_K_8.Tk
import RhoMinK.Rows.Q_RM_K_4.Proof

namespace RhoMinK

open DK in
/-- **Q-RM-K.8** (Theorem ALL-K with Proposition PHI, the gadgets D_k, Proposition T_k and the
NGT-L1 floor). -/
theorem q_rm_k_8 : Stmt_Q_RM_K_8 := by
  refine ⟨fun k D hD => phi_door hD, doorK_door, ?_, ?_, ?_⟩
  · intro k hk B h hB
    have hD := doorK_door k (by omega)
    exact tk hk hD.1 hD.2 B h hB
  · intro k n hk hn p q hpq
    have hD := doorK_door k (by omega)
    exact allk hk hD.1 hD.2 n hn p q hpq
  · intro k n hk hn
    exact q_rm_k_4 k n (by omega) (by omega)

end RhoMinK
