module
import SWEExactMomentsR5
open MeasureTheory
open scoped ENNReal
set_option autoImplicit false
example : ∀ x : ℝ, (if x=1 then (∞:ℝ≥0∞) else 0) < ∞ := by
  rw [iff_false_intro SWER5.null_infinity_fixture.2.2.2]
