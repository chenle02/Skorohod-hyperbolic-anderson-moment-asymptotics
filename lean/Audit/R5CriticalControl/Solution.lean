import Mathlib
import SWEExactMomentsR5.CriticalControl

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Finset Filter Metric Topology
open scoped ENNReal MeasureTheory BigOperators Topology

/-- Original: SWER5.critical_exp_lintegral; SWEExactMomentsR5/CriticalControl.lean:12. -/
theorem SWECompanionAudit.SWER5.critical_exp_lintegral :
  (∫⁻ (x : ℝ), ENNReal.ofReal (Real.exp x) ∂ProbabilityTheory.expMeasure 1 = ⊤) :=
  @_root_.SWER5.critical_exp_lintegral

/-- Original: SWER5.critical_exp_not_integrable; SWEExactMomentsR5/CriticalControl.lean:30. -/
theorem SWECompanionAudit.SWER5.critical_exp_not_integrable :
  (¬MeasureTheory.Integrable (ε := ℝ) (fun x => Real.exp x) (ProbabilityTheory.expMeasure 1)) :=
  @_root_.SWER5.critical_exp_not_integrable

/-- Original: SWER5.critical_probability; SWEExactMomentsR5/CriticalControl.lean:41. -/
theorem SWECompanionAudit.SWER5.critical_probability :
  (MeasureTheory.IsProbabilityMeasure (ProbabilityTheory.expMeasure 1)) :=
  @_root_.SWER5.critical_probability

/-- Original: SWER5.critical_max_tail; SWEExactMomentsR5/CriticalControl.lean:44. -/
theorem SWECompanionAudit.SWER5.critical_max_tail :
  (∀ (t : ℝ),
          0 ≤ t → (ProbabilityTheory.expMeasure 1) {x | t < Max.max x 0} = ENNReal.ofReal (Real.exp (-t))) :=
  @_root_.SWER5.critical_max_tail

/-- Original: SWER5.critical_max_lintegral; SWEExactMomentsR5/CriticalControl.lean:59. -/
theorem SWECompanionAudit.SWER5.critical_max_lintegral :
  (∫⁻ (x : ℝ), ENNReal.ofReal (Real.exp (Max.max x 0)) ∂ProbabilityTheory.expMeasure 1 = ⊤) :=
  @_root_.SWER5.critical_max_lintegral

/-- Original: SWER5.critical_max_not_integrable; SWEExactMomentsR5/CriticalControl.lean:65. -/
theorem SWECompanionAudit.SWER5.critical_max_not_integrable :
  (¬MeasureTheory.Integrable (ε := ℝ) (fun x => Real.exp (Max.max x 0))
            (ProbabilityTheory.expMeasure 1)) :=
  @_root_.SWER5.critical_max_not_integrable

/-- Original: SWER5.critical_max_fixture; SWEExactMomentsR5/CriticalControl.lean:73. -/
theorem SWECompanionAudit.SWER5.critical_max_fixture :
  (MeasureTheory.IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) ∧
          (Measurable (β := ℝ) fun (x : ℝ) => Max.max x 0) ∧
            (∀ (x : ℝ), 0 ≤ Max.max x 0) ∧
              (∀ (t : ℝ),
                  0 ≤ t →
                    (ProbabilityTheory.expMeasure 1) {x | t < Max.max x 0} =
                      ENNReal.ofReal (Real.exp (-t))) ∧
                ¬MeasureTheory.Integrable (ε := ℝ) (fun x => Real.exp (Max.max x 0))
                    (ProbabilityTheory.expMeasure 1)) :=
  @_root_.SWER5.critical_max_fixture

/-- Original: SWER5.critical_radius_square; SWEExactMomentsR5/CriticalControl.lean:87. -/
theorem SWECompanionAudit.SWER5.critical_radius_square :
  (∀ {R : ℝ}, 0 < R → ∀ (x : ℝ), R * √(Max.max x 0 / R) ^ 2 = Max.max x 0) :=
  @_root_.SWER5.critical_radius_square

/-- Original: SWER5.critical_radius_tail; SWEExactMomentsR5/CriticalControl.lean:92. -/
theorem SWECompanionAudit.SWER5.critical_radius_tail :
  (∀ {R : ℝ},
          0 < R →
            ∀ (a : ℝ),
              0 ≤ a →
                (ProbabilityTheory.expMeasure 1) {x | a < √(Max.max x 0 / R)} =
                  ENNReal.ofReal (Real.exp (-R * a ^ 2))) :=
  @_root_.SWER5.critical_radius_tail

/-- Original: SWER5.critical_radius_not_integrable; SWEExactMomentsR5/CriticalControl.lean:112. -/
theorem SWECompanionAudit.SWER5.critical_radius_not_integrable :
  (∀ {R : ℝ},
          0 < R →
            ¬MeasureTheory.Integrable (ε := ℝ) (fun x => Real.exp (R * √(Max.max x 0 / R) ^ 2))
                (ProbabilityTheory.expMeasure 1)) :=
  @_root_.SWER5.critical_radius_not_integrable

/-- Original: SWER5.critical_radius_fixture; SWEExactMomentsR5/CriticalControl.lean:117. -/
theorem SWECompanionAudit.SWER5.critical_radius_fixture :
  (∀ (R : ℝ),
          0 < R →
            MeasureTheory.IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) ∧
              (Measurable (β := ℝ) fun (x : ℝ) => √(Max.max x 0 / R)) ∧
                (∀ (x : ℝ), 0 ≤ √(Max.max x 0 / R)) ∧
                  (∀ (a : ℝ),
                      0 ≤ a →
                        (ProbabilityTheory.expMeasure 1) {x | a < √(Max.max x 0 / R)} =
                          ENNReal.ofReal (Real.exp (-R * a ^ 2))) ∧
                    ¬MeasureTheory.Integrable (ε := ℝ) (fun x => Real.exp (R * √(Max.max x 0 / R) ^ 2))
                        (ProbabilityTheory.expMeasure 1)) :=
  @_root_.SWER5.critical_radius_fixture

/-- Original: SWER5.critical_extension_rejected; SWEExactMomentsR5/CriticalControl.lean:128. -/
theorem SWECompanionAudit.SWER5.critical_extension_rejected :
  ((∀ (μ : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure μ] (rho : ℝ → ℝ),
            Measurable rho →
              (∀ (x : ℝ), 0 ≤ rho x) →
                (∀ (a : ℝ), 0 ≤ a → μ {x | a < rho x} ≤ ENNReal.ofReal (Real.exp (-a ^ 2))) →
                  MeasureTheory.Integrable (ε := ℝ) (fun x => Real.exp (rho x ^ 2)) μ) →
          False) :=
  @_root_.SWER5.critical_extension_rejected
