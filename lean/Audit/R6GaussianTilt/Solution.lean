module
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Function.LpSeminorm.Count
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic
public import SWEExactMomentsR6.GaussianTilt
set_option autoImplicit false
@[expose] public section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
universe u u_1 v
namespace SWECompanionAudit

noncomputable def SWEGaussianTilt.tilt {Ω : Type u} (X : Ω → ℝ) (v : ℝ≥0) (ω : Ω) : ℝ := Real.exp (X ω - (v:ℝ)/2)

theorem SWEGaussianTilt.tilt_pos :
    (∀ {Ω : Type u_1} [MeasurableSpace Ω] (X : Ω → ℝ) (v : NNReal) (ω : Ω),
            0 < SWECompanionAudit.SWEGaussianTilt.tilt X v ω) := by
  exact @_root_.SWEGaussianTilt.tilt_pos

theorem SWEGaussianTilt.tilt_norm_rpow :
    (∀ {Ω : Type u_1} [MeasurableSpace Ω] (X : Ω → ℝ) (v : NNReal) (q : ℝ) (ω : Ω),
            ‖SWECompanionAudit.SWEGaussianTilt.tilt X v ω‖ ^ q = Real.exp (-(q * ↑v / 2)) * Real.exp (q * X ω)) := by
  exact @_root_.SWEGaussianTilt.tilt_norm_rpow

theorem SWEGaussianTilt.tilt_aestronglyMeasurable :
    (∀ {Ω : Type u_1} [inst : MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} {X : Ω → ℝ} {v : NNReal},
            ProbabilityTheory.HasLaw X (ProbabilityTheory.gaussianReal 0 v) μ →
              MeasureTheory.AEStronglyMeasurable (SWECompanionAudit.SWEGaussianTilt.tilt X v) μ) := by
  exact @_root_.SWEGaussianTilt.tilt_aestronglyMeasurable

theorem SWEGaussianTilt.tilt_norm_rpow_integrable :
    (∀ {Ω : Type u_1} [inst : MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} {X : Ω → ℝ} {v : NNReal},
            ProbabilityTheory.HasLaw X (ProbabilityTheory.gaussianReal 0 v) μ →
              ∀ (q : ℝ), MeasureTheory.Integrable (ε := ℝ) (fun ω => ‖SWECompanionAudit.SWEGaussianTilt.tilt X v ω‖ ^ q) μ) := by
  exact @_root_.SWEGaussianTilt.tilt_norm_rpow_integrable

theorem SWEGaussianTilt.tilt_moment :
    (∀ {Ω : Type u_1} [inst : MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} {X : Ω → ℝ} {v : NNReal},
            ProbabilityTheory.HasLaw X (ProbabilityTheory.gaussianReal 0 v) μ →
              ∀ (q : ℝ), ∫ (ω : Ω), ‖SWECompanionAudit.SWEGaussianTilt.tilt X v ω‖ ^ q ∂μ = Real.exp ((q ^ 2 - q) * ↑v / 2)) := by
  exact @_root_.SWEGaussianTilt.tilt_moment

theorem SWEGaussianTilt.tilt_memLp :
    (∀ {Ω : Type u_1} [inst : MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} {X : Ω → ℝ} {v : NNReal},
            ProbabilityTheory.HasLaw X (ProbabilityTheory.gaussianReal 0 v) μ →
              ∀ {q : ℝ}, 0 < q → MeasureTheory.MemLp (SWECompanionAudit.SWEGaussianTilt.tilt X v) (ENNReal.ofReal q) μ) := by
  exact @_root_.SWEGaussianTilt.tilt_memLp

theorem SWEGaussianTilt.tilt_lpNorm :
    (∀ {Ω : Type u_1} [inst : MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} {X : Ω → ℝ} {v : NNReal},
            ProbabilityTheory.HasLaw X (ProbabilityTheory.gaussianReal 0 v) μ →
              ∀ {q : ℝ},
                0 < q →
                  MeasureTheory.lpNorm (SWECompanionAudit.SWEGaussianTilt.tilt X v) (ENNReal.ofReal q) μ =
                    Real.exp ((q - 1) * ↑v / 2)) := by
  exact @_root_.SWEGaussianTilt.tilt_lpNorm

theorem SWEGaussianTilt.holder_pairing :
    (∀ {Ω : Type u_1} [inst : MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} {X U : Ω → ℝ} {v : NNReal}
            {p q : ℝ},
            ProbabilityTheory.HasLaw X (ProbabilityTheory.gaussianReal 0 v) μ →
              p.HolderConjugate q →
                MeasureTheory.MemLp U (ENNReal.ofReal p) μ →
                  MeasureTheory.Integrable (ε := ℝ) (fun ω => U ω * SWECompanionAudit.SWEGaussianTilt.tilt X v ω) μ ∧
                    |∫ (ω : Ω), U ω * SWECompanionAudit.SWEGaussianTilt.tilt X v ω ∂μ| ≤
                      MeasureTheory.lpNorm U (ENNReal.ofReal p) μ * Real.exp ((q - 1) * ↑v / 2)) := by
  exact @_root_.SWEGaussianTilt.holder_pairing

theorem SWEGaussianTilt.pairing_lower :
    (∀ {Ω : Type u_1} [inst : MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} {X U : Ω → ℝ} {v : NNReal}
            {p q V : ℝ},
            ProbabilityTheory.HasLaw X (ProbabilityTheory.gaussianReal 0 v) μ →
              p.HolderConjugate q →
                MeasureTheory.MemLp U (ENNReal.ofReal p) μ →
                  ∫ (ω : Ω), U ω * SWECompanionAudit.SWEGaussianTilt.tilt X v ω ∂μ = V →
                    MeasureTheory.Integrable (ε := ℝ) (fun ω => U ω * SWECompanionAudit.SWEGaussianTilt.tilt X v ω) μ ∧
                      |V| * Real.exp (-((q - 1) * ↑v / 2)) ≤ MeasureTheory.lpNorm U (ENNReal.ofReal p) μ) := by
  exact @_root_.SWEGaussianTilt.pairing_lower

theorem SWEGaussianTilt.normalized_tilt_consumer :
    (∀ {Ω : Type u_1} [inst : MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} {X U : Ω → ℝ} {v : NNReal}
            {p R s V : ℝ},
            2 ≤ p →
              0 < R →
                ↑v = R * (p - 1) * s ^ 2 →
                  ProbabilityTheory.HasLaw X (ProbabilityTheory.gaussianReal 0 v) μ →
                    MeasureTheory.MemLp U (ENNReal.ofReal p) μ →
                      ∫ (ω : Ω), U ω * SWECompanionAudit.SWEGaussianTilt.tilt X v ω ∂μ = V →
                        0 < V →
                          MeasureTheory.MemLp (SWECompanionAudit.SWEGaussianTilt.tilt X v) (ENNReal.ofReal (p / (p - 1))) μ ∧
                            MeasureTheory.lpNorm (SWECompanionAudit.SWEGaussianTilt.tilt X v) (ENNReal.ofReal (p / (p - 1))) μ =
                                Real.exp (R * s ^ 2 / 2) ∧
                              MeasureTheory.Integrable (ε := ℝ) (fun ω => U ω * SWECompanionAudit.SWEGaussianTilt.tilt X v ω)
                                  μ ∧
                                V * Real.exp (-R * s ^ 2 / 2) ≤ MeasureTheory.lpNorm U (ENNReal.ofReal p) μ) := by
  exact @_root_.SWEGaussianTilt.normalized_tilt_consumer

end SWECompanionAudit
