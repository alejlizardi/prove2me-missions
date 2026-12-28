import Mathlib.Data.ZMod.Basic

namespace DijkstraThree

/-- A configuration of the ring of `n` machines `0, 1, ..., n-1`: machine `i` holds the value
`x i` in `{0,1,2}`, with arithmetic mod 3. The source assumes `n ≥ 3`. The definitions below are
written for every `n`, but they are the source's ring only for `n ≥ 3`; statements about the ring
must carry that hypothesis, or one that implies it. -/
abbrev Config (n : ℕ) : Type := Fin n → ZMod 3

/-- The value `x_j` for a natural number `j < n`. For `j ≥ n` it is `0`; for `n ≥ 3` the rules
below never read such a value. -/
def cell {n : ℕ} (x : Config n) (j : ℕ) : ZMod 3 :=
  if h : j < n then x ⟨j, h⟩ else 0

/-- The condition of machine `i` holds in the configuration `x`:
* bottom (`i = 0`): `x_0 + 1 = x_1`;
* top (`i = n-1`): `x_{n-2} = x_0` and `x_{n-1} ≠ x_{n-2} + 1`;
* other machines (`0 < i < n-1`): `x_i + 1 = x_{i-1}` or `x_i + 1 = x_{i+1}`.

For `n ≥ 3` the three cases are disjoint and no natural subtraction truncates. -/
def Enabled {n : ℕ} (x : Config n) (i : Fin n) : Prop :=
  if i.val = 0 then
    cell x 0 + 1 = cell x 1
  else if i.val = n - 1 then
    cell x (n - 2) = cell x 0 ∧ cell x (n - 1) ≠ cell x (n - 2) + 1
  else
    cell x i.val + 1 = cell x (i.val - 1) ∨ cell x i.val + 1 = cell x (i.val + 1)

instance {n : ℕ} (x : Config n) (i : Fin n) : Decidable (Enabled x i) := by
  delta Enabled
  infer_instance

/-- The value that the action of machine `i` writes into `x_i`:
* bottom (`i = 0`): `x_0 - 1`;
* top (`i = n-1`): `x_{n-2} + 1`;
* other machines (`0 < i < n-1`): `x_i + 1`. -/
def newValue {n : ℕ} (x : Config n) (i : Fin n) : ZMod 3 :=
  if i.val = 0 then
    cell x 0 - 1
  else if i.val = n - 1 then
    cell x (n - 2) + 1
  else
    cell x i.val + 1

/-- The configuration after machine `i` has performed its action in `x`: the value of machine `i`
is replaced by `newValue x i`, and all other machines keep their values. Whether machine `i` is
enabled is not checked here; `Step` requires it. -/
def move {n : ℕ} (x : Config n) (i : Fin n) : Config n :=
  Function.update x i (newValue x i)

/-- `y` is obtained from `x` by one step: some enabled machine is picked and performs its
action. -/
def Step {n : ℕ} (x y : Config n) : Prop :=
  ∃ i : Fin n, Enabled x i ∧ y = move x i

end DijkstraThree
