module
import SWEExactMomentsR5
open MeasureTheory Filter
open scoped ENNReal
set_option autoImplicit false

/-- A concrete actual feature law, not an assumed radius expectation. -/
example : Integrable (fun _ : ℝ => ‖(1:ℂ)‖^2) (Measure.dirac (0:ℝ)) ∧
    (∫ _ : ℝ, ‖(1:ℂ)‖^2 ∂Measure.dirac (0:ℝ)) ≤ 2 := by
  have ht (a : ℝ) (_ha : 0 ≤ a) :
      Measure.dirac (0:ℝ) {ω : ℝ | ENNReal.ofReal a < SWEExtendedRadius.radius (0 : ℝ →L[ℝ] ℝ) 0 0} ≤
      ENNReal.ofReal (Real.exp (-1*a^2)) := by
    simp [SWEExtendedRadius.zero_map_feasible]
  have hc : ∀ᵐ _ω : ℝ ∂Measure.dirac (0:ℝ), ∀ f : ℝ,
      ‖(0:ℝ) - (0 : ℝ →L[ℝ] ℝ) f‖ ≤ 0 →
      ‖(1:ℂ)‖^2 ≤ Real.exp (2*1*((0:ℝ)+0)) * Real.exp ((1-1/2)*1*‖f‖^2) := by
    apply Eventually.of_forall
    intro ω f _hf
    norm_num <;> positivity
  have h := SWER5.feature_radius_observable_bound (Measure.dirac (0:ℝ))
    (0 : ℝ →L[ℝ] ℝ) isCompactOperator_zero (fun _ : ℝ => (0:ℝ)) measurable_const
    (fun _ : ℝ => (1:ℂ)) measurable_const (eps:=0) (R:=1) (eta:=1/2) (D:=0) (accuracy:=0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht hc
  simpa using h.2.2

set_option pp.proofs false in
#print SWER5.feature_radius_controlwise
#print axioms SWER5.feature_radius_controlwise
set_option pp.proofs false in
#print SWER5.feature_radius_observable_bound
#print axioms SWER5.feature_radius_observable_bound
