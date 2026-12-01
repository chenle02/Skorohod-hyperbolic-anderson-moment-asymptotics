module
import SWEExactMomentsR5
open MeasureTheory
set_option autoImplicit false
/-- Corruption: on the positive fixture, replace reciprocal margin 1/eta=2
by margin eta=1/2 in the claimed expectation bound. The exact integral is 1. -/
example : (∫ _ : ℝ, ‖(1:ℂ)‖^2 ∂Measure.dirac (0:ℝ)) ≤ 1/2 := by
  norm_num
