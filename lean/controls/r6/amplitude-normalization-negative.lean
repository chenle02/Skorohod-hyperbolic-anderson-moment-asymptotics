module
import SWEExactMomentsR6.AmplitudeScaling
set_option autoImplicit false
open SWER6Limits SWER6Amplitude
example : Real.sqrt ((1 / 4 : ℝ) * (1 : ℝ) ^ (1 : ℝ)) *
    physicalRadius (1 / 4) (3 - 1 / 2) 1 1 5 ^ ((1 / 2) / 2 : ℝ) =
    physicalRadius (1 / 4) (3 - 1 / 2) 1 1 5 ^ (3 / 2 : ℝ) := by
  simp only [iff_false_intro normalization_factor_required]
