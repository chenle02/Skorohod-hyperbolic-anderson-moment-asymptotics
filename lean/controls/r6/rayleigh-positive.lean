module
import SWEExactMomentsR6.RayleighControls
set_option autoImplicit false
open MeasureTheory Set SWERayleighPositivity

example (μ : Measure ℝ) (g : Unit → ℝ → ℝ) (k : Unit → ℝ) (V : ℝ → ℝ) :
    spectral μ g k V = sSup (Set.range (fun i => (∫ x, V x * (g i x)^2 ∂μ) - k i)) := rfl

example :
    0 < phi (Measure.dirac (0:ℝ)) (fun (_ : Unit) (_ : ℝ) => 1) (fun _ => 0)
      (fun (_ : ℝ) (_ : ℝ) => (1:ℝ)) - (1:ℝ)/8 := by
  exact positive_integral_fixture

example :
    phi (Measure.dirac (0:ℝ)) (fun (_ : Unit) (_ : ℝ) => 1) (fun _ => 0)
      (fun (_ : ℝ) (_ : ℝ) => (0:ℝ)) = 0 := by
  exact zero_potential_fixture

