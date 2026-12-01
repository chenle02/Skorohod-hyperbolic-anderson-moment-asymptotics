import Mathlib
import SWEExactMomentsR5.RadiusApplication

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Finset Filter Metric Topology
open scoped ENNReal MeasureTheory BigOperators Topology
universe u_1

/-- Original: SWER5.exp_tail_lintegral; SWEExactMomentsR5/RadiusApplication.lean:13. -/
theorem SWECompanionAudit.SWER5.exp_tail_lintegral :
  (∀ {Ω : Type u_1} [inst : MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
          [MeasureTheory.IsProbabilityMeasure μ] (X : Ω → ℝ),
          Measurable X →
            (∀ (ω : Ω), 0 ≤ X ω) →
              ∀ {c : ℝ},
                0 ≤ c →
                  c < 1 →
                    (∀ (t : ℝ), 0 ≤ t → μ {ω | t < X ω} ≤ ENNReal.ofReal (Real.exp (-t))) →
                      ∫⁻ (ω : Ω), ENNReal.ofReal (Real.exp (c * X ω)) ∂μ ≤ ENNReal.ofReal (1 / (1 - c))) :=
  @_root_.SWER5.exp_tail_lintegral

/-- Original: SWER5.exp_tail_integrable_bound; SWEExactMomentsR5/RadiusApplication.lean:74. -/
theorem SWECompanionAudit.SWER5.exp_tail_integrable_bound :
  (∀ {Ω : Type u_1} [inst : MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
          [MeasureTheory.IsProbabilityMeasure μ] (X : Ω → ℝ),
          Measurable X →
            (∀ (ω : Ω), 0 ≤ X ω) →
              ∀ {c : ℝ},
                0 ≤ c →
                  c < 1 →
                    (∀ (t : ℝ), 0 ≤ t → μ {ω | t < X ω} ≤ ENNReal.ofReal (Real.exp (-t))) →
                      MeasureTheory.Integrable (ε := ℝ) (fun ω => Real.exp (c * X ω)) μ ∧
                        ∫ (ω : Ω), Real.exp (c * X ω) ∂μ ≤ 1 / (1 - c)) :=
  @_root_.SWER5.exp_tail_integrable_bound

/-- Original: SWER5.gaussian_radius_integrable_bound; SWEExactMomentsR5/RadiusApplication.lean:91. -/
theorem SWECompanionAudit.SWER5.gaussian_radius_integrable_bound :
  (∀ {Ω : Type u_1} [inst : MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
          [MeasureTheory.IsProbabilityMeasure μ] (rho : Ω → ℝ),
          Measurable rho →
            (∀ (ω : Ω), 0 ≤ rho ω) →
              ∀ {R eta : ℝ},
                0 < R →
                  0 < eta →
                    eta ≤ 1 →
                      (∀ (a : ℝ), 0 ≤ a → μ {ω | a < rho ω} ≤ ENNReal.ofReal (Real.exp (-R * a ^ 2))) →
                        MeasureTheory.Integrable (ε := ℝ) (fun ω => Real.exp ((1 - eta) * R * rho ω ^ 2))
                            μ ∧
                          ∫ (ω : Ω), Real.exp ((1 - eta) * R * rho ω ^ 2) ∂μ ≤ 1 / eta) :=
  @_root_.SWER5.gaussian_radius_integrable_bound

/-- Original: SWER5.zero_radius_consumer; SWEExactMomentsR5/RadiusApplication.lean:124. -/
theorem SWECompanionAudit.SWER5.zero_radius_consumer :
  (∀ {Ω : Type u_1} [inst : MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
          [MeasureTheory.IsProbabilityMeasure μ] {R eta : ℝ},
          0 < R →
            0 < eta →
              eta ≤ 1 →
                MeasureTheory.Integrable (ε := ℝ) (fun x => Real.exp ((1 - eta) * R * 0 ^ 2)) μ ∧
                  ∫ (x : Ω), Real.exp ((1 - eta) * R * 0 ^ 2) ∂μ ≤ 1 / eta) :=
  @_root_.SWER5.zero_radius_consumer

/-- Original: SWER5.extended_radius_ae_finite; SWEExactMomentsR5/RadiusApplication.lean:140. -/
theorem SWECompanionAudit.SWER5.extended_radius_ae_finite :
  (∀ {Ω : Type u_1} [inst : MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (rho : Ω → ENNReal)
          {R : ℝ},
          0 < R →
            (∀ (a : ℝ), 0 ≤ a → μ {ω | ENNReal.ofReal a < rho ω} ≤ ENNReal.ofReal (Real.exp (-R * a ^ 2))) →
              ∀ᵐ (ω : Ω) ∂μ, rho ω < ⊤) :=
  @_root_.SWER5.extended_radius_ae_finite

/-- Original: SWER5.extended_radius_toReal_tail; SWEExactMomentsR5/RadiusApplication.lean:171. -/
theorem SWECompanionAudit.SWER5.extended_radius_toReal_tail :
  (∀ {Ω : Type u_1} [inst : MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (rho : Ω → ENNReal)
          {R : ℝ},
          0 < R →
            (∀ (a : ℝ), 0 ≤ a → μ {ω | ENNReal.ofReal a < rho ω} ≤ ENNReal.ofReal (Real.exp (-R * a ^ 2))) →
              ∀ (a : ℝ), 0 ≤ a → μ {ω | a < (rho ω).toReal} ≤ ENNReal.ofReal (Real.exp (-R * a ^ 2))) :=
  @_root_.SWER5.extended_radius_toReal_tail

/-- Original: SWER5.extended_radius_integrable_bound; SWEExactMomentsR5/RadiusApplication.lean:186. -/
theorem SWECompanionAudit.SWER5.extended_radius_integrable_bound :
  (∀ {Ω : Type u_1} [inst : MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
          [MeasureTheory.IsProbabilityMeasure μ] (rho : Ω → ENNReal),
          Measurable rho →
            ∀ {R eta : ℝ},
              0 < R →
                0 < eta →
                  eta ≤ 1 →
                    (∀ (a : ℝ),
                        0 ≤ a → μ {ω | ENNReal.ofReal a < rho ω} ≤ ENNReal.ofReal (Real.exp (-R * a ^ 2))) →
                      (∀ᵐ (ω : Ω) ∂μ, rho ω < ⊤) ∧
                        (Measurable (β := ℝ) fun (ω : Ω) => (rho ω).toReal) ∧
                          MeasureTheory.Integrable (ε := ℝ)
                              (fun ω => Real.exp ((1 - eta) * R * (rho ω).toReal ^ 2)) μ ∧
                            ∫ (ω : Ω), Real.exp ((1 - eta) * R * (rho ω).toReal ^ 2) ∂μ ≤ 1 / eta) :=
  @_root_.SWER5.extended_radius_integrable_bound

/-- Original: SWER5.observable_square_integrable_bound; SWEExactMomentsR5/RadiusApplication.lean:201. -/
theorem SWECompanionAudit.SWER5.observable_square_integrable_bound :
  (∀ {Ω : Type u_1} [inst : MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
          [MeasureTheory.IsProbabilityMeasure μ] (rho : Ω → ENNReal),
          Measurable rho →
            ∀ (W : Ω → ℂ),
              Measurable W →
                ∀ {R eta D eps : ℝ},
                  0 < R →
                    0 < eta →
                      eta ≤ 1 →
                        (∀ (a : ℝ),
                            0 ≤ a →
                              μ {ω | ENNReal.ofReal a < rho ω} ≤ ENNReal.ofReal (Real.exp (-R * a ^ 2))) →
                          (∀ᵐ (ω : Ω) ∂μ,
                              ‖W ω‖ ^ 2 ≤
                                Real.exp (2 * R * (D + eps)) *
                                  Real.exp ((1 - eta) * R * (rho ω).toReal ^ 2)) →
                            (∀ᵐ (ω : Ω) ∂μ, rho ω < ⊤) ∧
                              MeasureTheory.Integrable (ε := ℝ) (fun ω => ‖W ω‖ ^ 2) μ ∧
                                ∫ (ω : Ω), ‖W ω‖ ^ 2 ∂μ ≤ Real.exp (2 * R * (D + eps)) / eta) :=
  @_root_.SWER5.observable_square_integrable_bound

/-- Original: SWER5.null_infinity_fixture; SWEExactMomentsR5/RadiusApplication.lean:229. -/
theorem SWECompanionAudit.SWER5.null_infinity_fixture :
  ((Measurable (β := ENNReal) fun (x : ℝ) => if x = 1 then (⊤ : ENNReal) else 0) ∧
          (∀ (a : ℝ),
              0 ≤ a →
                (MeasureTheory.Measure.dirac (0 : ℝ)) {x | ENNReal.ofReal a < if x = 1 then (⊤ : ENNReal) else 0} ≤
                  ENNReal.ofReal (Real.exp (-a ^ 2))) ∧
            (∀ᵐ (x : ℝ) ∂MeasureTheory.Measure.dirac (0 : ℝ), (if x = 1 then (⊤ : ENNReal) else 0) < (⊤ : ENNReal)) ∧
              ¬∀ (x : ℝ), (if x = 1 then (⊤ : ENNReal) else 0) < (⊤ : ENNReal)) :=
  @_root_.SWER5.null_infinity_fixture

/-- Original: SWER5.top_toReal_false_friend; SWEExactMomentsR5/RadiusApplication.lean:250. -/
theorem SWECompanionAudit.SWER5.top_toReal_false_friend :
  ((∀ (a : ℝ),
            0 ≤ a →
              (MeasureTheory.Measure.dirac (0 : ℝ)) {x | a < ENNReal.toReal ⊤} ≤
                ENNReal.ofReal (Real.exp (-a ^ 2))) ∧
          ¬∀ᵐ (_x : ℝ) ∂MeasureTheory.Measure.dirac (0 : ℝ), LT.lt (α := ENNReal) ⊤ ⊤) :=
  @_root_.SWER5.top_toReal_false_friend

/-- Original: SWER5.null_infinity_observable_consumer; SWEExactMomentsR5/RadiusApplication.lean:260. -/
theorem SWECompanionAudit.SWER5.null_infinity_observable_consumer :
  (@MeasureTheory.Integrable ℝ _ _ _ Real.measurableSpace (fun x => ‖(1 : ℂ)‖ ^ 2)
            (MeasureTheory.Measure.dirac (0 : ℝ)) ∧
          (@MeasureTheory.integral _ _ _ _ Real.measurableSpace (MeasureTheory.Measure.dirac (0 : ℝ)) fun x =>
              ‖(1 : ℂ)‖ ^ 2) ≤
            2) :=
  @_root_.SWER5.null_infinity_observable_consumer
