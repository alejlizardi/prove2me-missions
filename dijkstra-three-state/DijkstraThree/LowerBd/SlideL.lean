import DijkstraThree.LowerBd.Tools

namespace DijkstraThree

theorem slide_one_L (u v : List Sym) (q : ℕ) :
    Slide (u ++ Os q ++ .L :: v) (u ++ .L :: (Os q ++ v)) := by
  induction q generalizing u with
  | zero => exact (Slide.rfl' _).cast rfl (by weq)
  | succ q ih =>
    exact ((ih (u ++ [.O])).trans' ((Slide.one (WStepE.moveL u (Os q ++ v))).cast
      (by weq) rfl)).cast (by weq) (by weq)

/-- A block of `L` slides left over a block of holes, inside any word. -/
theorem low_slide_L (u v : List Sym) (q p : ℕ) :
    Slide (u ++ Os q ++ Ls p ++ v) (u ++ Ls p ++ Os q ++ v) := by
  induction p generalizing u with
  | zero => exact (Slide.rfl' _).cast rfl (by weq)
  | succ p ih =>
    exact ((slide_one_L u (Ls p ++ v) q).trans' ((ih (u ++ [.L])).cast
      (by weq) rfl)).cast (by weq) (by weq)

end DijkstraThree
