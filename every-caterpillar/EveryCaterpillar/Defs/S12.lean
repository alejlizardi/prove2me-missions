import Mathlib.Combinatorics.SimpleGraph.Basic


namespace EveryCaterpillar

open SimpleGraph

/-- `S(1,2)`, the double star with 1 and 2 leaves, on `t = 5` vertices. The spine is `a b` with
`a = 0` and `b = 1`; the leaf at `a` is `l = 2`; the leaves at `b` are `m = 3` and `m' = 4`. The
edges are `ab`, `al`, `bm`, `bm'`. -/
def S12 : SimpleGraph (Fin 5) :=
  fromEdgeSet {s(0, 1), s(0, 2), s(1, 3), s(1, 4)}

end EveryCaterpillar
