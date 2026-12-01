import Mathlib
import SWEExactMomentsR5.FeatureConsumer

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Finset Filter Metric Topology
open scoped ENNReal MeasureTheory BigOperators Topology
universe u_1 u_2 u_3

namespace SWECompanionAudit.SWEExtendedRadius
variable {H B : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [NormedAddCommGroup B] [NormedSpace ℝ B]
noncomputable def radius (T : H →L[ℝ] B) (eps : ℝ) (z : B) : ℝ≥0∞ :=
  ⨅ f : H, ⨅ (_ : ‖z - T f‖ ≤ eps), ENNReal.ofReal ‖f‖
end SWECompanionAudit.SWEExtendedRadius

/-- Original: SWER5.feature_radius_controlwise; SWEExactMomentsR5/FeatureConsumer.lean:13. -/
theorem SWECompanionAudit.SWER5.feature_radius_controlwise :
  (∀ {Ω : Type u_1} {H : Type u_2} {B : Type u_3} [inst : MeasurableSpace Ω]
          [inst_1 : NormedAddCommGroup H] [inst_2 : InnerProductSpace ℝ H] [CompleteSpace H]
          [inst_4 : NormedAddCommGroup B] [inst_5 : NormedSpace ℝ B] [inst_6 : MeasurableSpace B]
          [BorelSpace B] (μ : MeasureTheory.Measure Ω) (T : H →L[ℝ] B),
          IsCompactOperator.{u_2, u_3} (M₁ := H) (M₂ := B) ⇑T →
            ∀ (Y : Ω → B),
              Measurable Y →
                ∀ (W : Ω → ℂ) {eps R eta D accuracy : ℝ},
                  0 ≤ eps →
                    0 < R →
                      (∀ (a : ℝ),
                          0 ≤ a →
                            μ {ω | ENNReal.ofReal a < SWECompanionAudit.SWEExtendedRadius.radius T eps (Y ω)} ≤
                              ENNReal.ofReal (Real.exp (-R * a ^ 2))) →
                        (∀ᵐ (ω : Ω) ∂μ,
                            ∀ (f : H),
                              ‖HSub.hSub (β := B) (Y ω) (T f : B)‖ ≤ eps →
                                ‖W ω‖ ^ 2 ≤
                                  Real.exp (2 * R * (D + accuracy)) * Real.exp ((1 - eta) * R * ‖f‖ ^ 2)) →
                          (Measurable (β := ENNReal) fun (ω : Ω) => SWECompanionAudit.SWEExtendedRadius.radius T eps (Y ω)) ∧
                            (∀ᵐ (ω : Ω) ∂μ, SWECompanionAudit.SWEExtendedRadius.radius T eps (Y ω) < ⊤) ∧
                              (∀ᵐ (ω : Ω) ∂μ,
                                  ∃ f,
                                    ‖HSub.hSub (β := B) (Y ω) (T f : B)‖ ≤ eps ∧
                                      ‖f‖ = (SWECompanionAudit.SWEExtendedRadius.radius T eps (Y ω)).toReal) ∧
                                ∀ᵐ (ω : Ω) ∂μ,
                                  ‖W ω‖ ^ 2 ≤
                                    Real.exp (2 * R * (D + accuracy)) *
                                      Real.exp
                                        ((1 - eta) * R * (SWECompanionAudit.SWEExtendedRadius.radius T eps (Y ω)).toReal ^ 2)) :=
  @_root_.SWER5.feature_radius_controlwise

/-- Original: SWER5.feature_radius_observable_bound; SWEExactMomentsR5/FeatureConsumer.lean:50. -/
theorem SWECompanionAudit.SWER5.feature_radius_observable_bound :
  (∀ {Ω : Type u_1} {H : Type u_2} {B : Type u_3} [inst : MeasurableSpace Ω]
          [inst_1 : NormedAddCommGroup H] [inst_2 : InnerProductSpace ℝ H] [CompleteSpace H]
          [inst_4 : NormedAddCommGroup B] [inst_5 : NormedSpace ℝ B] [inst_6 : MeasurableSpace B]
          [BorelSpace B] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
          (T : H →L[ℝ] B),
          IsCompactOperator.{u_2, u_3} (M₁ := H) (M₂ := B) ⇑T →
            ∀ (Y : Ω → B),
              Measurable Y →
                ∀ (W : Ω → ℂ),
                  Measurable W →
                    ∀ {eps R eta D accuracy : ℝ},
                      0 ≤ eps →
                        0 < R →
                          0 < eta →
                            eta ≤ 1 →
                              (∀ (a : ℝ),
                                  0 ≤ a →
                                    μ {ω | ENNReal.ofReal a < SWECompanionAudit.SWEExtendedRadius.radius T eps (Y ω)} ≤
                                      ENNReal.ofReal (Real.exp (-R * a ^ 2))) →
                                (∀ᵐ (ω : Ω) ∂μ,
                                    ∀ (f : H),
                                      ‖HSub.hSub (β := B) (Y ω) (T f : B)‖ ≤ eps →
                                        ‖W ω‖ ^ 2 ≤
                                          Real.exp (2 * R * (D + accuracy)) *
                                            Real.exp ((1 - eta) * R * ‖f‖ ^ 2)) →
                                  (∀ᵐ (ω : Ω) ∂μ, SWECompanionAudit.SWEExtendedRadius.radius T eps (Y ω) < ⊤) ∧
                                    (∀ᵐ (ω : Ω) ∂μ,
                                        ∃ f,
                                          ‖HSub.hSub (β := B) (Y ω) (T f : B)‖ ≤ eps ∧
                                            ‖f‖ = (SWECompanionAudit.SWEExtendedRadius.radius T eps (Y ω)).toReal) ∧
                                      MeasureTheory.Integrable (ε := ℝ) (fun ω => ‖W ω‖ ^ 2) μ ∧
                                        ∫ (ω : Ω), ‖W ω‖ ^ 2 ∂μ ≤ Real.exp (2 * R * (D + accuracy)) / eta) :=
  @_root_.SWER5.feature_radius_observable_bound
