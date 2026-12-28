import Definitions.Def_DijkstraThree_Ring

namespace DijkstraThree

/-- A configuration is legitimate if exactly one machine is enabled. -/
def Legit {n : ℕ} (x : Config n) : Prop :=
  ∃! i : Fin n, Enabled x i

instance {n : ℕ} (x : Config n) : Decidable (Legit x) := by
  delta Legit ExistsUnique
  infer_instance

end DijkstraThree
