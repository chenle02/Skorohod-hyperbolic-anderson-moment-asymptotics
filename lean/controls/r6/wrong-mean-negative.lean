module
import SWEExactMomentsR6.GaussianTilt
import Mathlib.MeasureTheory.Function.LpSeminorm.Count
open MeasureTheory ProbabilityTheory SWEGaussianTilt
open scoped ENNReal NNReal
set_option autoImplicit false
-- Corruption: nonzero Gaussian mean is falsely treated as centered.
example : lpNorm (tilt id 0) (ENNReal.ofReal (2:ℝ)) (gaussianReal 1 0) = 1 := by
  simp [gaussianReal_zero_var, lpNorm, eLpNorm_dirac, tilt, Real.exp_eq_one_iff]
