module
import SWEExactMomentsR5
open MeasureTheory
set_option autoImplicit false
/-- Corruption: discard the controlwise premise. The same zero-feature law
with W=2 has squared-norm expectation4, not at most2. -/
example : (∫ _ : ℝ, ‖(2:ℂ)‖^2 ∂Measure.dirac (0:ℝ)) ≤ 2 := by
  norm_num
