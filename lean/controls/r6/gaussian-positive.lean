module
import SWEExactMomentsR6.GaussianControls
set_option autoImplicit false
open MeasureTheory ProbabilityTheory SWEGaussianTilt
open scoped ENNReal NNReal

example (x : ℝ) (v : ℝ≥0) : tilt id v x = Real.exp (x - (v : ℝ) / 2) := rfl

example :
    lpNorm (tilt id 0) (ENNReal.ofReal (2:ℝ)) (gaussianReal 1 0) = Real.exp 1 := by
  exact SWEGaussianTiltControls.wrong_mean_norm

example :
    let μ : Measure ℝ := (1/2 : ℝ≥0∞) • Measure.dirac 0 + (1/2 : ℝ≥0∞) • Measure.dirac 1
    let U : ℝ → ℝ := fun x => if x=0 then -1 else 3
    U 0 < 0 ∧ (0:ℝ)<U 1 ∧
      Integrable (fun x => U x * tilt (fun _ : ℝ => 0) 0 x) μ ∧
      (1:ℝ) ≤ lpNorm U (ENNReal.ofReal (2:ℝ)) μ := by
  exact SWEGaussianTiltControls.signed_observable_consumer

