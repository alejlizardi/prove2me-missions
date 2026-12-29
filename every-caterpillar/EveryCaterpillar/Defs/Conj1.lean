import FMS1.Defs.MaxRunningTime


namespace EveryCaterpillar

def Conj1AtTwoT {W : Type*} [Fintype W] (T : SimpleGraph W) : Prop :=
  ∀ n : ℕ, 2 * Fintype.card W ≤ n → FMS1.maxRunningTime T n + 1 ≤ Fintype.card W

end EveryCaterpillar
