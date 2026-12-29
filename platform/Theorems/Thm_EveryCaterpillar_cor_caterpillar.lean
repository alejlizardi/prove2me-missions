import Definitions.Def_EveryCaterpillar_Caterpillar
import Definitions.Def_EveryCaterpillar_Conj1
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Set.Card
import Mathlib.Order.Bounds.Basic
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Order.Lattice.Nat

namespace EveryCaterpillar

theorem cor_caterpillar {W : Type*} [Fintype W] (T : SimpleGraph W) (hT : IsCaterpillar T) :
    Conj1AtTwoT T := by sorry

end EveryCaterpillar
