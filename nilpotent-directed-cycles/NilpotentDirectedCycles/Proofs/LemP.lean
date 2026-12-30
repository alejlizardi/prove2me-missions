import NilpotentDirectedCycles.Defs.Reserved
import NilpotentDirectedCycles.Defs.Rich
import NilpotentDirectedCycles.Proofs.Lem2
import NilpotentDirectedCycles.Proofs.LemCopies
import NilpotentDirectedCycles.Support.ConjAct

/-! (P): the digraph `L(H; A')` of the subgroup in the lifting lemma is again rich. -/

namespace NilpotentDirectedCycles

universe u

/-- (P). Let `K` be a finite nilpotent group, `A i` label sets, and `d` the data of the lifting lemma: a
normal subgroup `H`, non-empty `C i ⊆ A i` and a Hamiltonian cycle of `L(K/H; C mod H)`, with the label
sets `A' = d.liftLabels` of `H` that they define. Suppose `H ≠ K`, and `H` is the normal closure of the
differences of the layers `C j`, `j ∈ J`, for a non-empty set `J` of reserved layers. Then `L(H; A')` is
rich, with the following data (`R`): the group `X` is `K / H` (identification `e`); it acts on `V(H)` by
conjugation; the index set is `J` (identification `f`); the layer `n(j, x)` is the copy `(j, x)`; and for
any enumeration `C_j = {c_0, …, c_{r_j}}` of the reserved layers, `v_{j,i}` is the image of
`c_i c_0⁻¹` in `V(H)`, `1 ≤ i ≤ r_j`.

The source does not write the hypothesis `hK`, that every prime dividing `|K|` lies in the set `primes`
(the primes dividing `|G|`). It is needed, since richness asks it of `X = K / H`; where the source uses
(P) it holds. -/
theorem lem_P {primes : Finset ℕ} {K : Type u} [Group K] [Finite K] [Group.IsNilpotent K]
    (hK : (Nat.card K).primeFactors ⊆ primes)
    {m : ℕ} [NeZero m] {A C : ZMod m → Set K} {H : Subgroup K} [H.Normal] (d : LiftData A C H)
    (hne : H ≠ ⊤) (J : Set (ZMod m)) (hJ : J.Nonempty) (hres : ∀ j ∈ J, Reserved C H j)
    (hH : H = Subgroup.normalClosure (⋃ j ∈ J, layerDifferences C j))
    (r : J → ℕ) (c : (j : J) → Fin (r j + 1) → K) (hc : ∀ j : J, C j = Set.range (c j)) :
    ∃ (R : RichData primes d.liftLabels) (e : R.X ≃* K ⧸ H) (f : R.J ≃ J)
      (hr : ∀ j, R.r j = r (f j)),
      (∀ (x : R.X) (k : K) (h h' : H), (k : K ⧸ H) = e x → (h' : K) = k * h * k⁻¹ →
        R.act x (h : FrattiniQuot H) = (h' : FrattiniQuot H)) ∧
      (∀ j x, d.IsCopy (f j) (e x) (R.layer j x)) ∧
      (∀ j (i : Fin (R.r j)), ∃ h : H,
        (h : K) = c (f j) (Fin.cast (hr j) i).succ * (c (f j) 0)⁻¹ ∧
          R.vec j i = (h : FrattiniQuot H)) := by
  have hA : ∀ i, (A i).Nonempty := fun i => (d.nonempty i).mono (d.subset i)
  obtain ⟨act, hact, htriv⟩ := exists_conjAct H
  have hnt : Nontrivial (K ⧸ H) := QuotientGroup.nontrivial_iff.mpr hne
  have hJne : ∀ j : J, Reserved C H j := fun j => hres j j.2
  choose layer hlayer _ using fun (j : J) (x : K ⧸ H) =>
    (lem_copies A C hA H d j (hJne j) x).1
  have hcmem : ∀ (j : J) i, c j i ∈ C j := fun j i => by rw [hc j]; exact ⟨i, rfl⟩
  -- the labels of the copy `(j, x)`
  have hlab : ∀ (j : J) (x : K ⧸ H) (i : Fin (r j + 1)), ∃ h : H,
      (h : K) = d.rep (layer j x) * c j i * (d.rep (layer j x + 1))⁻¹ := by
    intro j x i
    have h := ((lem_copies A C hA H d j (hJne j) x).2 _ (hlayer j x)).1
    obtain ⟨y, -, hy⟩ := (Set.ext_iff.mp h _).mpr ⟨c j i, hcmem j i, rfl⟩
    exact ⟨y, hy⟩
  choose label hlabel using hlab
  have hrange : ∀ (j : J) (x : K ⧸ H), d.liftLabels (layer j x) = Set.range (label j x) := by
    intro j x
    have h := ((lem_copies A C hA H d j (hJne j) x).2 _ (hlayer j x)).1
    ext y
    constructor
    · intro hy
      obtain ⟨a, ha, hya⟩ := (Set.ext_iff.mp h _).mp ⟨y, hy, rfl⟩
      rw [hc j] at ha
      obtain ⟨i, rfl⟩ := ha
      exact ⟨i, Subtype.ext ((hlabel j x i).trans hya.symm)⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨y, hy, hya⟩ := (Set.ext_iff.mp h _).mpr ⟨c j i, hcmem j i, rfl⟩
      rwa [← Subtype.ext (hya.trans (hlabel j x i).symm)]
  -- the vectors `v_{j,i}`
  have hdiff : ∀ (j : J) (i : Fin (r j)), ∃ h : H, (h : K) = c j i.succ * (c j 0)⁻¹ := by
    intro j i
    refine ⟨⟨_, ?_⟩, rfl⟩
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
      hJne j _ (hcmem j i.succ) _ (hcmem j 0), mul_inv_cancel]
  choose w hw using hdiff
  have hlabel_eq : ∀ (j : J) (x : K ⧸ H) (i : Fin (r j)),
      ((label j x i.succ * (label j x 0)⁻¹ : H) : FrattiniQuot H) =
        act x (w j i : FrattiniQuot H) := by
    intro j x i
    have hx := (hlayer j x).2.2
    refine (Eq.trans (by rw [hx]) (hact (d.rep (layer j x)) (w j i) _ ?_)).symm
    rw [Subgroup.coe_mul, Subgroup.coe_inv, hlabel, hlabel, hw]
    group
  have hgen : Subgroup.closure {v : FrattiniQuot H | ∃ (j : J) (x : K ⧸ H), ∃ i : Fin (r j),
      v = act x (w j i : FrattiniQuot H)} = ⊤ := by
    have hH' : H = Subgroup.normalClosure {g : K | ∃ i ∈ J, g ∈ layerDifferences C i} := by
      refine hH.trans (congrArg _ ?_)
      ext g
      simp only [Set.mem_iUnion, Set.mem_setOf_eq, exists_prop]
    refine top_le_iff.mp ((lem_2 A C hA H d J hres hH').1.ge.trans ((Subgroup.closure_le _).mpr ?_))
    rintro v ⟨j, hj, x, n, hn, g, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    obtain rfl : n = layer ⟨j, hj⟩ x :=
      (lem_copies A C hA H d j (hres j hj) x).1.unique hn (hlayer ⟨j, hj⟩ x)
    rw [hrange] at ha hb
    obtain ⟨i, rfl⟩ := ha
    obtain ⟨i', rfl⟩ := hb
    have key : ∀ i, ((label ⟨j, hj⟩ x i * (label ⟨j, hj⟩ x 0)⁻¹ : H) : FrattiniQuot H) ∈
        Subgroup.closure {v : FrattiniQuot H | ∃ (j : J) (x : K ⧸ H), ∃ i : Fin (r j),
          v = act x (w j i : FrattiniQuot H)} := by
      intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · rw [mul_inv_cancel]
        exact one_mem _
      · exact Subgroup.subset_closure ⟨⟨j, hj⟩, x, i, hlabel_eq _ x i⟩
    have h := mul_mem (key i) (inv_mem (key i'))
    rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul] at h
    have e : label ⟨j, hj⟩ x i * (label ⟨j, hj⟩ x 0)⁻¹ *
        (label ⟨j, hj⟩ x i' * (label ⟨j, hj⟩ x 0)⁻¹)⁻¹ =
        label ⟨j, hj⟩ x i * (label ⟨j, hj⟩ x i')⁻¹ := by group
    rwa [e] at h
  let R : RichData primes d.liftLabels :=
    { nonempty := fun n => by
        obtain ⟨y, hy, -⟩ := (Set.ext_iff.mp (d.coe_liftLabels n) _).mpr
          ⟨d.lab n, d.lab_mem n, rfl, rfl⟩
        exact ⟨y, hy⟩
      X := K ⧸ H
      primeFactors_subset := (Nat.primeFactors_mono (Subgroup.card_quotient_dvd_card H)
        Nat.card_pos.ne').trans hK
      act := act
      act_trivial := htriv
      J := J
      layer := layer
      layer_injective := by
        rintro ⟨j, x⟩ ⟨j', x'⟩ h
        dsimp only at h
        have h1 := hlayer j x
        rw [h] at h1
        exact Prod.ext (Subtype.ext (h1.2.1.symm.trans (hlayer j' x').2.1))
          (h1.2.2.symm.trans (hlayer j' x').2.2)
      r := r
      label := label
      layer_eq := hrange
      vec := fun j i => (w j i : FrattiniQuot H)
      label_eq := hlabel_eq
      generate := hgen }
  refine ⟨R, MulEquiv.refl _, Equiv.refl _, fun _ => rfl, ?_, hlayer, fun j i => ⟨w j i, hw j i, rfl⟩⟩
  intro x k h h' hx hh
  obtain rfl : (k : K ⧸ H) = x := hx
  exact hact k h h' hh

end NilpotentDirectedCycles
