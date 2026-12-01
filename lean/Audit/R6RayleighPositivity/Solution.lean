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
public import SWEExactMomentsR6.RayleighPositivity
set_option autoImplicit false
@[expose] public section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
universe u u_1 u_2 v
namespace SWECompanionAudit

noncomputable def SWERayleighPositivity.spectral {X : Type u} {I : Type v} [MeasurableSpace X] (μ : Measure X) (g : I → X → ℝ) (k : I → ℝ) (V : X → ℝ) : ℝ := sSup (Set.range (fun i => (∫ x, V x * (g i x)^2 ∂μ) - k i))

noncomputable def SWERayleighPositivity.phi {X : Type u} {I : Type v} [MeasurableSpace X] (μ : Measure X) (g : I → X → ℝ) (k : I → ℝ) (V : ℝ → X → ℝ) : ℝ := ∫ t in Set.Icc (0:ℝ) 1, Real.sqrt (SWERayleighPositivity.spectral μ g k (V t))

theorem SWERayleighPositivity.broad_test_lower :
    (∀ {X : Type u_1} {I : Type u_2} [inst : MeasurableSpace X] (μ : MeasureTheory.Measure X)
            (g : I → X → ℝ) (k : I → ℝ) (V : X → ℝ) (a b C σ ell0 : ℝ),
            0 < σ →
              0 < C →
                (∀ (i : I), ∫ (x : X), g i x ^ 2 ∂μ = 1) →
                  (∀ (i : I), 0 ≤ k i) →
                    (∀ (i : I), MeasureTheory.Integrable (ε := ℝ) (fun x => V x * g i x ^ 2) μ) →
                      BddAbove (α := ℝ) (Set.range fun (i : I) => ∫ (x : X), σ * V x * g i x ^ 2 ∂μ - k i) →
                        (∀ (ell : ℝ),
                            ell0 ≤ ell →
                              0 < ell → ∃ i, a / ell ≤ ∫ (x : X), V x * g i x ^ 2 ∂μ ∧ k i ≤ b / ell ^ 2) →
                          ell0 ≤ C / σ →
                            (a / C - b / C ^ 2) * σ ^ 2 ≤
                              SWECompanionAudit.SWERayleighPositivity.spectral μ g k fun x => σ * V x) := by
  exact @_root_.SWERayleighPositivity.broad_test_lower

theorem SWERayleighPositivity.coefficient_pos :
    (∀ (a b C : ℝ), 0 < a → 0 ≤ b → 0 < C → 2 * b / a < C → 0 < a / C - b / C ^ 2) := by
  exact @_root_.SWERayleighPositivity.coefficient_pos

theorem SWERayleighPositivity.phi_lower :
    (∀ {X : Type u_1} {I : Type u_2} [inst : MeasurableSpace X] (μ : MeasureTheory.Measure X)
            (g : I → X → ℝ) (k : I → ℝ) (V : ℝ → X → ℝ) (c σ : ℝ),
            0 ≤ c →
              0 ≤ σ →
                (∀ t ∈ Set.Icc 0 1, c * σ ^ 2 ≤ SWECompanionAudit.SWERayleighPositivity.spectral μ g k (V t)) →
                  @MeasureTheory.Integrable ℝ _ _ _ MeasureTheory.MeasureSpace.toMeasurableSpace
                      (fun t => √(SWECompanionAudit.SWERayleighPositivity.spectral μ g k (V t)))
                      (MeasureTheory.Measure.restrict MeasureTheory.MeasureSpace.volume (Set.Icc 0 1)) →
                    √c * σ ≤ SWECompanionAudit.SWERayleighPositivity.phi μ g k V) := by
  exact @_root_.SWERayleighPositivity.phi_lower

theorem SWERayleighPositivity.positive_objective :
    (∀ {X : Type u_1} {I : Type u_2} [inst : MeasurableSpace X] (μ : MeasureTheory.Measure X)
            (g : I → X → ℝ) (k : I → ℝ) (V : ℝ → X → ℝ) (c σ cost : ℝ),
            0 < c →
              0 < σ →
                σ * cost < 2 * √c →
                  (∀ t ∈ Set.Icc 0 1, c * σ ^ 2 ≤ SWECompanionAudit.SWERayleighPositivity.spectral μ g k (V t)) →
                    @MeasureTheory.Integrable ℝ _ _ _ MeasureTheory.MeasureSpace.toMeasurableSpace
                        (fun t => √(SWECompanionAudit.SWERayleighPositivity.spectral μ g k (V t)))
                        (MeasureTheory.Measure.restrict MeasureTheory.MeasureSpace.volume (Set.Icc 0 1)) →
                      0 < SWECompanionAudit.SWERayleighPositivity.phi μ g k V - σ ^ 2 * cost / 2) := by
  exact @_root_.SWERayleighPositivity.positive_objective

theorem SWERayleighPositivity.broad_positive_consumer :
    (∀ {X : Type u_1} {I : Type u_2} [inst : MeasurableSpace X] (μ : MeasureTheory.Measure X)
            (g : I → X → ℝ) (k : I → ℝ) (V : ℝ → X → ℝ) (a b C σ ell0 cost : ℝ),
            0 < a →
              0 ≤ b →
                0 < C →
                  2 * b / a < C →
                    0 < σ →
                      ell0 ≤ C / σ →
                        σ * cost < 2 * √(a / C - b / C ^ 2) →
                          (∀ (i : I), ∫ (x : X), g i x ^ 2 ∂μ = 1) →
                            (∀ (i : I), 0 ≤ k i) →
                              (∀ t ∈ Set.Icc 0 1,
                                  ∀ (i : I),
                                    MeasureTheory.Integrable (ε := ℝ) (fun x => V t x * g i x ^ 2) μ) →
                                (∀ t ∈ Set.Icc 0 1,
                                    BddAbove (α := ℝ)
                                      (Set.range fun (i : I) => ∫ (x : X), σ * V t x * g i x ^ 2 ∂μ - k i)) →
                                  (∀ t ∈ Set.Icc 0 1,
                                      ∀ (ell : ℝ),
                                        ell0 ≤ ell →
                                          0 < ell →
                                            ∃ i,
                                              a / ell ≤ ∫ (x : X), V t x * g i x ^ 2 ∂μ ∧ k i ≤ b / ell ^ 2) →
                                    @MeasureTheory.Integrable ℝ _ _ _
                                        MeasureTheory.MeasureSpace.toMeasurableSpace
                                        (fun t => √(SWECompanionAudit.SWERayleighPositivity.spectral μ g k fun x => σ * V t x))
                                        (MeasureTheory.Measure.restrict MeasureTheory.MeasureSpace.volume
                                          (Set.Icc 0 1)) →
                                      (∀ t ∈ Set.Icc 0 1,
                                          (a / C - b / C ^ 2) * σ ^ 2 ≤
                                            SWECompanionAudit.SWERayleighPositivity.spectral μ g k fun x => σ * V t x) ∧
                                        (√(a / C - b / C ^ 2) * σ ≤
                                            SWECompanionAudit.SWERayleighPositivity.phi μ g k fun t x => σ * V t x) ∧
                                          0 <
                                            (SWECompanionAudit.SWERayleighPositivity.phi μ g k fun t x => σ * V t x) -
                                              σ ^ 2 * cost / 2) := by
  exact @_root_.SWERayleighPositivity.broad_positive_consumer

theorem SWERayleighPositivity.exists_small_scale :
    (∀ (C c ell0 cost : ℝ), 0 < C → 0 < c → ∃ σ, 0 < σ ∧ ell0 ≤ C / σ ∧ σ * cost < 2 * √c) := by
  exact @_root_.SWERayleighPositivity.exists_small_scale

theorem SWERayleighPositivity.exists_positive_objective :
    (∀ {X : Type u_1} {I : Type u_2} [inst : MeasurableSpace X] (μ : MeasureTheory.Measure X)
            (g : I → X → ℝ) (k : I → ℝ) (V : ℝ → X → ℝ) (a b C ell0 cost : ℝ),
            0 < a →
              0 ≤ b →
                0 < C →
                  2 * b / a < C →
                    (∀ (i : I), ∫ (x : X), g i x ^ 2 ∂μ = 1) →
                      (∀ (i : I), 0 ≤ k i) →
                        (∀ t ∈ Set.Icc 0 1,
                            ∀ (i : I), MeasureTheory.Integrable (ε := ℝ) (fun x => V t x * g i x ^ 2) μ) →
                          (∀ (σ : ℝ),
                              0 < σ →
                                ∀ t ∈ Set.Icc 0 1,
                                  BddAbove (α := ℝ)
                                    (Set.range fun (i : I) => ∫ (x : X), σ * V t x * g i x ^ 2 ∂μ - k i)) →
                            (∀ t ∈ Set.Icc 0 1,
                                ∀ (ell : ℝ),
                                  ell0 ≤ ell →
                                    0 < ell →
                                      ∃ i, a / ell ≤ ∫ (x : X), V t x * g i x ^ 2 ∂μ ∧ k i ≤ b / ell ^ 2) →
                              (∀ (σ : ℝ),
                                  0 < σ →
                                    @MeasureTheory.Integrable ℝ _ _ _
                                      MeasureTheory.MeasureSpace.toMeasurableSpace
                                      (fun t => √(SWECompanionAudit.SWERayleighPositivity.spectral μ g k fun x => σ * V t x))
                                      (MeasureTheory.Measure.restrict MeasureTheory.MeasureSpace.volume
                                        (Set.Icc 0 1))) →
                                ∃ σ,
                                  0 < σ ∧
                                    0 <
                                      (SWECompanionAudit.SWERayleighPositivity.phi μ g k fun t x => σ * V t x) -
                                        σ ^ 2 * cost / 2) := by
  exact @_root_.SWERayleighPositivity.exists_positive_objective

end SWECompanionAudit
