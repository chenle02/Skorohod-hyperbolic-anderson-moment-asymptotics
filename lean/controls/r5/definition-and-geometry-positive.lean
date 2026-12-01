module
import SWEExactMomentsR5
open Set Metric Topology MeasureTheory
open scoped ENNReal
set_option autoImplicit false
#print SWERadiusCompact.rieszWeak
example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (w : WeakDual ℝ H) : SWERadiusCompact.rieszWeak w =
      toWeakSpace ℝ H ((InnerProductSpace.toDual ℝ H).symm (WeakDual.toStrongDual w)) := rfl
example : IsCompact ((ContinuousLinearMap.id ℝ ℝ) '' closedBall (0 : ℝ) 2) :=
  SWERadiusCompact.image_ball_compact _ isCompactOperator_id 2
example : IsClosed {z : ℝ | ∃ f : ℝ, ‖f‖ ≤ 2 ∧ ‖z - ContinuousLinearMap.id ℝ ℝ f‖ ≤ 1} :=
  SWERadiusCompact.approximation_sublevel_closed _ isCompactOperator_id 2 1 (by norm_num)
example : ¬ ∃ f : ℝ, ‖f‖ ≤ 0 ∧ ‖(1 : ℝ) - ContinuousLinearMap.id ℝ ℝ f‖ ≤ 0 := by
  simp

example : ¬ Integrable (fun x : ℝ => Real.exp ((Real.sqrt (max x 0))^2)) (ProbabilityTheory.expMeasure 1) := by
  simpa using SWER5.critical_radius_not_integrable (R:=1) (by norm_num)
example : ∀ᵐ x : ℝ ∂Measure.dirac (0:ℝ), (if x=1 then (∞:ℝ≥0∞) else 0) < ∞ :=
  SWER5.null_infinity_fixture.2.2.1

#print SWEExtendedRadius.radius
example (T : ℝ →L[ℝ] ℝ) (eps z : ℝ) : SWEExtendedRadius.radius T eps z =
    ⨅ f : ℝ, ⨅ (_ : ‖z - T f‖ ≤ eps), ENNReal.ofReal ‖f‖ := rfl
example : Measurable (SWEExtendedRadius.radius (0 : ℝ →L[ℝ] ℝ) 0) :=
  SWEExtendedRadius.radius_measurable _ isCompactOperator_zero 0 le_rfl
