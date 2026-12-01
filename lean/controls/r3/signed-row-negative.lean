import SWEExactMomentsR3.Covariance
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
open MeasureTheory
open SWEExactMomentsR3.Covariance
set_option autoImplicit false

def sgn (b : Bool) : ℝ := if b then 1 else -1
def signedK (z : Bool × Bool) : ℝ := sgn z.1 * sgn z.2

-- The signed row integral is zero, but the absolute-row constant is two.
-- Omitting absolute values would falsely force this covariance to vanish.
example : |∫ z, signedK z * inner ℝ (sgn z.1) (sgn z.2)
      ∂Measure.count.prod Measure.count| ≤ 0 := by
  rw [integral_prod _ Integrable.of_finite]
  norm_num [signedK, sgn, integral_count, Real.inner_apply]
