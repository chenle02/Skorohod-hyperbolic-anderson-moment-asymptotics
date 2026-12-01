import SWEExactMomentsR3.Covariance
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
open MeasureTheory
open SWEExactMomentsR3.Covariance
set_option autoImplicit false

def sgn (b : Bool) : ℝ := if b then 1 else -1
def signedK (z : Bool × Bool) : ℝ := sgn z.1 * sgn z.2

example : Integrable (fun z => signedK z * inner ℝ (sgn z.1) (sgn z.2))
    (Measure.count.prod Measure.count) ∧
    |∫ z, signedK z * inner ℝ (sgn z.1) (sgn z.2)
      ∂Measure.count.prod Measure.count| ≤
      2 * Real.sqrt (∫ b, ‖sgn b‖ ^ 2 ∂Measure.count) *
        Real.sqrt (∫ b, ‖sgn b‖ ^ 2 ∂Measure.count) := by
  apply schur_bound signedK .of_discrete 2 (by norm_num)
  · exact Filter.Eventually.of_forall fun _ => Integrable.of_finite
  · apply Filter.Eventually.of_forall
    intro x
    cases x <;> norm_num [signedK, sgn, integral_count]
  · exact Filter.Eventually.of_forall fun _ => Integrable.of_finite
  · apply Filter.Eventually.of_forall
    intro y
    cases y <;> norm_num [signedK, sgn, integral_count]
  · exact StronglyMeasurable.of_discrete
  · exact StronglyMeasurable.of_discrete
  · exact Integrable.of_finite
  · exact Integrable.of_finite

example : (∫ z, signedK z * inner ℝ (sgn z.1) (sgn z.2)
      ∂Measure.count.prod Measure.count) = 4 := by
  rw [integral_prod _ Integrable.of_finite]
  norm_num [signedK, sgn, integral_count, Real.inner_apply]

example (x : Bool) : (∫ y, signedK (x,y) ∂Measure.count) = 0 := by
  cases x <;> norm_num [signedK, sgn, integral_count]

example : Integrable (fun z : Bool × Bool => (0 : ℝ) * inner ℝ (sgn z.1) (sgn z.2))
    (Measure.count.prod Measure.count) ∧
    |∫ z : Bool × Bool, (0 : ℝ) * inner ℝ (sgn z.1) (sgn z.2)
      ∂Measure.count.prod Measure.count| ≤
      0 * Real.sqrt (∫ b, ‖sgn b‖^2 ∂Measure.count) *
        Real.sqrt (∫ b, ‖sgn b‖^2 ∂Measure.count) := by
  apply schur_bound (fun _ => 0) stronglyMeasurable_const 0 (by norm_num)
  · exact Filter.Eventually.of_forall fun _ => integrable_const 0
  · simp
  · exact Filter.Eventually.of_forall fun _ => integrable_const 0
  · simp
  · exact StronglyMeasurable.of_discrete
  · exact StronglyMeasurable.of_discrete
  · exact Integrable.of_finite
  · exact Integrable.of_finite

-- Zero-energy first input, without forcing the signed kernel to vanish.
example : Integrable (fun z => signedK z * inner ℝ (0 : ℝ) (sgn z.2))
    (Measure.count.prod Measure.count) ∧
    |∫ z, signedK z * inner ℝ (0 : ℝ) (sgn z.2)
      ∂Measure.count.prod Measure.count| ≤
      2 * Real.sqrt (∫ _b : Bool, ‖(0 : ℝ)‖ ^ 2 ∂Measure.count) *
        Real.sqrt (∫ b, ‖sgn b‖ ^ 2 ∂Measure.count) := by
  apply schur_bound signedK .of_discrete 2 (by norm_num) (f := fun _ : Bool => (0 : ℝ)) (g := sgn)
  · exact Filter.Eventually.of_forall fun _ => Integrable.of_finite
  · apply Filter.Eventually.of_forall
    intro x
    cases x <;> norm_num [signedK, sgn, integral_count]
  · exact Filter.Eventually.of_forall fun _ => Integrable.of_finite
  · apply Filter.Eventually.of_forall
    intro y
    cases y <;> norm_num [signedK, sgn, integral_count]
  · exact StronglyMeasurable.of_discrete
  · exact StronglyMeasurable.of_discrete
  · exact Integrable.of_finite
  · exact Integrable.of_finite

