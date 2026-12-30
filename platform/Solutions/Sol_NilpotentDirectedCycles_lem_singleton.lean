import Definitions.Def_NilpotentDirectedCycles_HamCycle
import Definitions.Def_NilpotentDirectedCycles_Layered
import Theorems.Thm_NilpotentDirectedCycles_lem_conn
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Logic.Relation

section

namespace NilpotentDirectedCycles

open scoped Pointwise

/-- A digraph with a directed Hamiltonian cycle is strongly connected. -/
theorem reach_of_hasHamCycle {V : Type*} [Finite V] (D : Digraph V) (h : HasHamCycle D) (x y : V) :
    Relation.ReflTransGen D.Adj x y := by
  obtain ⟨c, hc, hadj⟩ := h
  have hne : Nonempty V := ⟨x⟩
  have : NeZero (Nat.card V) := ⟨Nat.card_pos.ne'⟩
  have key : ∀ (i : ZMod (Nat.card V)) (n : ℕ),
      Relation.ReflTransGen D.Adj (c i) (c (i + (n : ZMod (Nat.card V)))) := by
    intro i n
    induction n with
    | zero => simpa using Relation.ReflTransGen.refl
    | succ n ih =>
      refine ih.tail ?_
      have := hadj (i + (n : ZMod (Nat.card V)))
      rwa [add_assoc, ← Nat.cast_succ] at this
  obtain ⟨i, rfl⟩ := hc.2 x
  obtain ⟨j, rfl⟩ := hc.2 y
  simpa using key i (j - i).val

/-- If the arcs of a finite digraph are `x → f x` with `f` injective, and every vertex is reached from
`x`, then the digraph has a directed Hamiltonian cycle: the orbit of `x`. -/
theorem hasHamCycle_of_orbit {V : Type*} [Finite V] (D : Digraph V) (f : V → V)
    (hf : Function.Injective f) (hD : ∀ x, D.Adj x (f x)) (x : V) (hx : ∀ y, ∃ n, f^[n] x = y) :
    HasHamCycle D := by
  have hne : Nonempty V := ⟨x⟩
  have : NeZero (Nat.card V) := ⟨Nat.card_pos.ne'⟩
  have hper : 0 < Function.minimalPeriod f x :=
    Function.minimalPeriod_pos_of_mem_periodicPts (hf.mem_periodicPts x)
  have hbij : Function.Bijective
      (fun i : Fin (Function.minimalPeriod f x) => f^[i.val] x) := by
    constructor
    · intro i j hij
      exact Fin.ext (Function.iterate_injOn_Iio_minimalPeriod i.2 j.2 hij)
    · intro y
      obtain ⟨n, rfl⟩ := hx y
      exact ⟨⟨n % Function.minimalPeriod f x, Nat.mod_lt _ hper⟩,
        Function.iterate_mod_minimalPeriod_eq⟩
  have hcard : Function.minimalPeriod f x = Nat.card V := by
    simpa using Nat.card_congr (Equiv.ofBijective _ hbij)
  refine ⟨fun i => f^[i.val] x, ⟨?_, ?_⟩, ?_⟩
  · intro i j hij
    apply ZMod.val_injective
    apply Function.iterate_injOn_Iio_minimalPeriod (f := f) (x := x) _ _ hij
    · rw [hcard]; exact ZMod.val_lt i
    · rw [hcard]; exact ZMod.val_lt j
  · intro y
    obtain ⟨n, rfl⟩ := hx y
    refine ⟨(n : ZMod (Nat.card V)), ?_⟩
    simp only [ZMod.val_natCast]
    rw [← hcard]
    exact Function.iterate_mod_minimalPeriod_eq
  · intro i
    have h1 : f^[(i + 1).val] x = f (f^[i.val] x) := by
      have h2 : (i + 1).val = (i.val + 1) % Function.minimalPeriod f x := by
        rw [hcard, ← ZMod.val_natCast]; simp
      rw [h2, Function.iterate_mod_minimalPeriod_eq, Function.iterate_succ_apply']
    simp only [h1]
    exact hD _

/-- A product of singletons is the singleton of the product. -/
theorem prod_map_singleton {ι K : Type*} [Group K] (f : ι → Set K) (g : ι → K)
    (h : ∀ i, f i = {g i}) (l : List ι) : (l.map f).prod = {(l.map g).prod} := by
  induction l with
  | nil => exact Set.singleton_one.symm
  | cons i l ih => rw [List.map_cons, List.prod_cons, ih, h, Set.singleton_mul_singleton,
      List.map_cons, List.prod_cons]

end NilpotentDirectedCycles

end

section

open NilpotentDirectedCycles
open scoped Pointwise

theorem solution {K : Type*} [Group K] [Finite K] {m : ℕ} [NeZero m] (A : ZMod m → Set K)
    (a : ZMod m → K) (hA : ∀ i, A i = {a i}) :
    HasHamCycle (layeredDigraph A) ↔
      Subgroup.closure {((List.range m).map fun i => a (i : ZMod m)).prod} = ⊤ := by
  have hprod : ((List.range m).map fun i => A (i : ZMod m)).prod =
      {((List.range m).map fun i => a (i : ZMod m)).prod} :=
    prod_map_singleton _ _ (fun _ => hA _) _
  have hconn := lem_conn A (fun i => by rw [hA]; exact Set.singleton_nonempty _)
  rw [hprod] at hconn
  rw [← hconn]
  constructor
  · exact fun h x y => reach_of_hasHamCycle _ h x y
  · intro h
    refine hasHamCycle_of_orbit _ (fun x => (x.1 + 1, x.2 * a x.1)) ?_ ?_ (0, 1) ?_
    · rintro ⟨i, k⟩ ⟨j, l⟩ hij
      simp only [Prod.mk.injEq, add_left_inj] at hij
      obtain ⟨rfl, h2⟩ := hij
      rw [mul_right_cancel h2]
    · intro x
      exact ⟨rfl, a x.1, by rw [hA]; rfl, rfl⟩
    · intro y
      induction h (0, 1) y with
      | refl => exact ⟨0, rfl⟩
      | tail _ hbc ih =>
        obtain ⟨n, hn⟩ := ih
        obtain ⟨h1, b, hb, h2⟩ := hbc
        rw [hA, Set.mem_singleton_iff] at hb
        refine ⟨n + 1, ?_⟩
        rw [Function.iterate_succ_apply', hn]
        exact Prod.ext h1.symm (by rw [h2, hb])

end
