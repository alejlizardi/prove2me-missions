import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace RainbowExample

/-- The constant `c0 = 3 / (2 log2 6) = 0.580279...`. -/
noncomputable def c0 : ℝ := 3 / (2 * Real.logb 2 6)

end RainbowExample
