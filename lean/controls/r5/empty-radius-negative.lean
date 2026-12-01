module
import SWEExactMomentsR5
open MeasureTheory
open scoped ENNReal
set_option autoImplicit false
example : SWEExtendedRadius.radius (0 : ℝ →L[ℝ] ℝ) 0 1 = 0 := by
  rw [SWEExtendedRadius.zero_map_empty]
  norm_num
