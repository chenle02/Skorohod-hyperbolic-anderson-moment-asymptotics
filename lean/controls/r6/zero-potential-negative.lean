module
import SWEExactMomentsR6.RayleighPositivity
open MeasureTheory Set SWERayleighPositivity
set_option autoImplicit false
-- Corrupted strict positivity with zero potential, actual integral and supremum.
example : 0 < phi (Measure.dirac (0:ℝ)) (fun (_ : Unit) (_ : ℝ) => 1) (fun _ => 0)
    (fun (_ : ℝ) (_ : ℝ) => (0:ℝ)) := by
  simp [phi, spectral]
