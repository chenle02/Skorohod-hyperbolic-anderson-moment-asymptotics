import Mathlib
import SWEExactMomentsR5.CompactRadius

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Finset Filter Metric Topology
open scoped ENNReal MeasureTheory BigOperators Topology
universe u_1 u_2

namespace SWECompanionAudit.SWERadiusCompact
variable {H B : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [NormedAddCommGroup B] [NormedSpace ℝ B]
noncomputable def rieszWeak : WeakDual ℝ H → WeakSpace ℝ H :=
  fun w => toWeakSpace ℝ H ((InnerProductSpace.toDual ℝ H).symm (WeakDual.toStrongDual w))
end SWECompanionAudit.SWERadiusCompact

/-- Original: SWERadiusCompact.rieszWeak_continuous; SWEExactMomentsR5/CompactRadius.lean:16. -/
theorem SWECompanionAudit.SWERadiusCompact.rieszWeak_continuous :
  (∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℝ H]
          [inst_2 : CompleteSpace H], Continuous.{u_1, u_1} (X := WeakDual ℝ H) SWECompanionAudit.SWERadiusCompact.rieszWeak) :=
  @_root_.SWERadiusCompact.rieszWeak_continuous

/-- Original: SWERadiusCompact.weak_ball_compact; SWEExactMomentsR5/CompactRadius.lean:29. -/
theorem SWECompanionAudit.SWERadiusCompact.weak_ball_compact :
  (∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℝ H] [CompleteSpace H]
          (r : ℝ), IsCompact (X := WeakSpace ℝ H) (⇑(toWeakSpace ℝ H) '' Metric.closedBall 0 r)) :=
  @_root_.SWERadiusCompact.weak_ball_compact

/-- Original: SWERadiusCompact.image_ball_closed; SWEExactMomentsR5/CompactRadius.lean:44. -/
theorem SWECompanionAudit.SWERadiusCompact.image_ball_closed :
  (∀ {H : Type u_1} {B : Type u_2} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℝ H]
          [CompleteSpace H] [inst_3 : NormedAddCommGroup B] [inst_4 : NormedSpace ℝ B] (T : H →L[ℝ] B)
          (r : ℝ), IsClosed.{u_2} (X := B) (⇑T '' Metric.closedBall 0 r)) :=
  @_root_.SWERadiusCompact.image_ball_closed

/-- Original: SWERadiusCompact.image_ball_compact; SWEExactMomentsR5/CompactRadius.lean:54. -/
theorem SWECompanionAudit.SWERadiusCompact.image_ball_compact :
  (∀ {H : Type u_1} {B : Type u_2} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℝ H]
          [CompleteSpace H] [inst_3 : NormedAddCommGroup B] [inst_4 : NormedSpace ℝ B] (T : H →L[ℝ] B),
          IsCompactOperator.{u_1, u_2} (M₁ := H) (M₂ := B) ⇑T →
            ∀ (r : ℝ), IsCompact.{u_2} (X := B) (⇑T '' Metric.closedBall 0 r)) :=
  @_root_.SWERadiusCompact.image_ball_compact

/-- Original: SWERadiusCompact.approximation_sublevel_closed; SWEExactMomentsR5/CompactRadius.lean:59. -/
theorem SWECompanionAudit.SWERadiusCompact.approximation_sublevel_closed :
  (∀ {H : Type u_1} {B : Type u_2} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℝ H]
          [CompleteSpace H] [inst_3 : NormedAddCommGroup B] [inst_4 : NormedSpace ℝ B] (T : H →L[ℝ] B),
          IsCompactOperator.{u_1, u_2} (M₁ := H) (M₂ := B) ⇑T →
            ∀ (r eps : ℝ),
              0 ≤ eps → IsClosed.{u_2} (X := B) {z | ∃ f, ‖f‖ ≤ r ∧ ‖HSub.hSub (β := B) z (T f : B)‖ ≤ eps}) :=
  @_root_.SWERadiusCompact.approximation_sublevel_closed
