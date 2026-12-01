import Mathlib
import SWEExactMomentsR5.RadiusDefinition

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Finset Filter Metric Topology
open scoped ENNReal MeasureTheory BigOperators Topology
universe u_1 u_2

namespace SWECompanionAudit.SWEExtendedRadius
variable {H B : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [NormedAddCommGroup B] [NormedSpace ℝ B]
noncomputable def radius (T : H →L[ℝ] B) (eps : ℝ) (z : B) : ℝ≥0∞ :=
  ⨅ f : H, ⨅ (_ : ‖z - T f‖ ≤ eps), ENNReal.ofReal ‖f‖
end SWECompanionAudit.SWEExtendedRadius

/-- Original: SWEExtendedRadius.radius_empty; SWEExactMomentsR5/RadiusDefinition.lean:14. -/
theorem SWECompanionAudit.SWEExtendedRadius.radius_empty :
  (∀ {H : Type u_1} {B : Type u_2} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℝ H]
          [CompleteSpace H] [inst_3 : NormedAddCommGroup B] [inst_4 : NormedSpace ℝ B] (T : H →L[ℝ] B)
          (eps : ℝ) (z : B),
          (¬∃ f, ‖HSub.hSub (β := B) z (T f : B)‖ ≤ eps) → SWECompanionAudit.SWEExtendedRadius.radius T eps z = ⊤) :=
  @_root_.SWEExtendedRadius.radius_empty

/-- Original: SWEExtendedRadius.radius_le_control; SWEExactMomentsR5/RadiusDefinition.lean:18. -/
theorem SWECompanionAudit.SWEExtendedRadius.radius_le_control :
  (∀ {H : Type u_1} {B : Type u_2} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℝ H]
          [CompleteSpace H] [inst_3 : NormedAddCommGroup B] [inst_4 : NormedSpace ℝ B] (T : H →L[ℝ] B)
          (eps : ℝ) (z : B) (f : H),
          ‖HSub.hSub (β := B) z (T f : B)‖ ≤ eps → SWECompanionAudit.SWEExtendedRadius.radius T eps z ≤ ENNReal.ofReal ‖f‖) :=
  @_root_.SWEExtendedRadius.radius_le_control

/-- Original: SWEExtendedRadius.radius_minimum; SWEExactMomentsR5/RadiusDefinition.lean:21. -/
theorem SWECompanionAudit.SWEExtendedRadius.radius_minimum :
  (∀ {H : Type u_1} {B : Type u_2} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℝ H]
          [CompleteSpace H] [inst_3 : NormedAddCommGroup B] [inst_4 : NormedSpace ℝ B] (T : H →L[ℝ] B)
          (eps : ℝ) (z : B),
          (∃ f, ‖HSub.hSub (β := B) z (T f : B)‖ ≤ eps) →
            ∃ f,
              ‖HSub.hSub (β := B) z (T f : B)‖ ≤ eps ∧ SWECompanionAudit.SWEExtendedRadius.radius T eps z = ENNReal.ofReal ‖f‖) :=
  @_root_.SWEExtendedRadius.radius_minimum

/-- Original: SWEExtendedRadius.radius_sublevel; SWEExactMomentsR5/RadiusDefinition.lean:27. -/
theorem SWECompanionAudit.SWEExtendedRadius.radius_sublevel :
  (∀ {H : Type u_1} {B : Type u_2} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℝ H]
          [CompleteSpace H] [inst_3 : NormedAddCommGroup B] [inst_4 : NormedSpace ℝ B] (T : H →L[ℝ] B)
          (eps : ℝ) (z : B) (a : ℝ),
          0 ≤ a →
            (SWECompanionAudit.SWEExtendedRadius.radius T eps z ≤ ENNReal.ofReal a ↔
              ∃ f, ‖f‖ ≤ a ∧ ‖HSub.hSub (β := B) z (T f : B)‖ ≤ eps)) :=
  @_root_.SWEExtendedRadius.radius_sublevel

/-- Original: SWEExtendedRadius.radius_measurable; SWEExactMomentsR5/RadiusDefinition.lean:39. -/
theorem SWECompanionAudit.SWEExtendedRadius.radius_measurable :
  (∀ {H : Type u_1} {B : Type u_2} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℝ H]
          [CompleteSpace H] [inst_3 : NormedAddCommGroup B] [inst_4 : NormedSpace ℝ B]
          [inst_5 : MeasurableSpace B] [BorelSpace B] (T : H →L[ℝ] B),
          IsCompactOperator.{u_1, u_2} (M₁ := H) (M₂ := B) ⇑T →
            ∀ (eps : ℝ), 0 ≤ eps → Measurable (SWECompanionAudit.SWEExtendedRadius.radius T eps)) :=
  @_root_.SWEExtendedRadius.radius_measurable

/-- Original: SWEExtendedRadius.zero_map_empty; SWEExactMomentsR5/RadiusDefinition.lean:59. -/
theorem SWECompanionAudit.SWEExtendedRadius.zero_map_empty :
  (SWECompanionAudit.SWEExtendedRadius.radius (0 : ℝ →L[ℝ] ℝ) 0 1 = ⊤) :=
  @_root_.SWEExtendedRadius.zero_map_empty

/-- Original: SWEExtendedRadius.zero_map_feasible; SWEExactMomentsR5/RadiusDefinition.lean:62. -/
theorem SWECompanionAudit.SWEExtendedRadius.zero_map_feasible :
  (SWECompanionAudit.SWEExtendedRadius.radius (0 : ℝ →L[ℝ] ℝ) 0 0 = 0) :=
  @_root_.SWEExtendedRadius.zero_map_feasible
