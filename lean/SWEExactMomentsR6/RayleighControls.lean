module
public import SWEExactMomentsR6.RayleighPositivity
open MeasureTheory Set SWERayleighPositivity
set_option autoImplicit false
public section
example (μ : Measure ℝ) (g : Unit → ℝ → ℝ) (k : Unit → ℝ) (V : ℝ → ℝ) :
  spectral μ g k V = sSup (Set.range (fun i => (∫ x, V x*(g i x)^2 ∂μ)-k i)) := rfl

theorem positive_integral_fixture :
    0 < phi (Measure.dirac (0:ℝ)) (fun (_ : Unit) (_ : ℝ) => 1) (fun _ => 0)
      (fun (_ : ℝ) (_ : ℝ) => (1:ℝ)) - (1:ℝ)/8 := by
  norm_num [phi, spectral]

theorem zero_potential_fixture :
    phi (Measure.dirac (0:ℝ)) (fun (_ : Unit) (_ : ℝ) => 1) (fun _ => 0)
      (fun (_ : ℝ) (_ : ℝ) => (0:ℝ)) = 0 := by
  simp [phi, spectral]
