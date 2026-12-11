import Definitions.Def_RhoMin_Dir
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Count

namespace RhoMin

structure ChainData where
  K : ℕ
  z : ℕ → ℕ
  a : ℕ → ℕ
  b : ℕ → ℕ
  c : ℕ → ℕ
  w : ℕ → ℕ
  I : ℕ → Finset ℕ
  X : Finset ℕ

def ChainData.M (C : ChainData) (j : ℕ) : Finset ℕ := insert (C.a j) (insert (C.b j) (C.I j))

structure IsChain (A : ℕ → ℕ → Prop) (C : ChainData) : Prop where
  cover : ∀ x ∈ C.X, x = C.z 0 ∨ ∃ j < C.K, x ∈ C.M j ∨ x = C.z (j + 1)
  Mdisj : ∀ i < C.K, ∀ j < C.K, i ≠ j → ∀ x, x ∈ C.M i → x ∉ C.M j
  zM : ∀ i ≤ C.K, ∀ j < C.K, C.z i ∉ C.M j
  zne : ∀ i ≤ C.K, ∀ j ≤ C.K, C.z i = C.z j → i = j
  aI : ∀ j < C.K, C.a j ∉ C.I j
  bI : ∀ j < C.K, C.b j ∉ C.I j
  ab : ∀ j < C.K, C.a j ≠ C.b j
  inM : ∀ j < C.K, ∀ u v, u ∈ C.X → v ∈ C.X → u ∉ C.M j → v ∈ C.M j → A u v →
    (u = C.z j ∧ v = C.a j) ∨ (u = C.z (j + 1) ∧ v = C.b j)
  outM : ∀ j < C.K, ∀ u v, u ∈ C.X → v ∈ C.X → u ∈ C.M j → v ∉ C.M j → A u v →
    (u = C.a j ∧ v = C.z (j + 1)) ∨ (u = C.b j ∧ v = C.z j)
  inI : ∀ j < C.K, ∀ u v, u ∈ C.X → v ∈ C.X → u ∉ C.I j → v ∈ C.I j → A u v →
    (u = C.a j ∧ v = C.w j) ∨ (u = C.b j ∧ v = C.c j)
  outI : ∀ j < C.K, ∀ u v, u ∈ C.X → v ∈ C.X → u ∈ C.I j → v ∉ C.I j → A u v →
    (u = C.c j ∧ v = C.a j) ∨ (u = C.w j ∧ v = C.b j)

/-- Every directed simple path inside `S` has at most `R` vertices. -/
def BoundR (A : ℕ → ℕ → Prop) (S : Finset ℕ) (R : ℕ) : Prop :=
  ∀ l : List ℕ, l.Nodup → Walk A l → (∀ x ∈ l, x ∈ S) → l.length ≤ R

/-- Every directed simple path inside `S` with an end at a corner has at most `L` vertices. -/
def BoundL (A : ℕ → ℕ → Prop) (S : Finset ℕ) (c w L : ℕ) : Prop :=
  ∀ l : List ℕ, l.Nodup → Walk A l → (∀ x ∈ l, x ∈ S) → (IsEnd c l ∨ IsEnd w l) → l.length ≤ L

/-- Two disjoint directed simple paths inside `S`, one with an end at `c`, one with an end at `w`, have
at most `M` vertices together. -/
def BoundM (A : ℕ → ℕ → Prop) (S : Finset ℕ) (c w M : ℕ) : Prop :=
  ∀ l₁ l₂ : List ℕ, l₁.Nodup → l₂.Nodup → Walk A l₁ → Walk A l₂ → (∀ x ∈ l₁, x ∈ S) →
    (∀ x ∈ l₂, x ∈ S) → (∀ x ∈ l₁, x ∉ l₂) → IsEnd c l₁ → IsEnd w l₂ → l₁.length + l₂.length ≤ M
end RhoMin
