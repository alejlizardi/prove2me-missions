import DijkstraThree.LowerBd.Tools

namespace DijkstraThree

theorem slide_one_R (u v : List Sym) (q : ℕ) :
    Slide (u ++ .R :: (Os q ++ v)) (u ++ Os q ++ .R :: v) := by
  induction q generalizing u with
  | zero => exact (Slide.rfl' _).cast rfl (by weq)
  | succ q ih =>
    exact ((Slide.one (WStepE.moveR u (Os q ++ v))).trans' ((ih (u ++ [.O])).cast
      (by weq) rfl)).cast (by weq) (by weq)

/-- A block of `R` slides right over a block of holes, inside any word. -/
theorem low_slide_R (u v : List Sym) (p q : ℕ) :
    Slide (u ++ Rs p ++ Os q ++ v) (u ++ Os q ++ Rs p ++ v) := by
  induction p generalizing v with
  | zero => exact (Slide.rfl' _).cast rfl (by weq)
  | succ p ih =>
    exact ((slide_one_R (u ++ Rs p) v q).trans' ((ih (.R :: v)).cast
      (by weq) rfl)).cast (by weq) (by weq)

end DijkstraThree
