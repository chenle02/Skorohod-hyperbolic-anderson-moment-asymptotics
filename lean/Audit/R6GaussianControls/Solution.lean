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
public import SWEExactMomentsR6.GaussianControls
set_option autoImplicit false
@[expose] public section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
universe u v
namespace SWECompanionAudit

noncomputable def SWEGaussianTilt.tilt {Ω : Type u} (X : Ω → ℝ) (v : ℝ≥0) (ω : Ω) : ℝ := Real.exp (X ω - (v:ℝ)/2)

theorem SWEGaussianTiltControls.wrong_mean_norm :
    (MeasureTheory.lpNorm (SWECompanionAudit.SWEGaussianTilt.tilt id 0) (ENNReal.ofReal 2)
              (ProbabilityTheory.gaussianReal 1 0) =
            Real.exp 1) := by
  exact @_root_.SWEGaussianTiltControls.wrong_mean_norm

theorem SWEGaussianTiltControls.signed_observable_consumer :
    (have μ :=
            HSMul.hSMul (β := MeasureTheory.Measure ℝ) (1 / 2 : ENNReal) (MeasureTheory.Measure.dirac 0) +
              HSMul.hSMul (β := MeasureTheory.Measure ℝ) (1 / 2 : ENNReal) (MeasureTheory.Measure.dirac 1);
          have U : ℝ → ℝ := fun x => if x = 0 then -1 else 3;
          U 0 < 0 ∧
            0 < U 1 ∧
              MeasureTheory.Integrable (ε := ℝ) (fun x => U x * SWECompanionAudit.SWEGaussianTilt.tilt (fun x => 0) 0 x) μ ∧
                1 ≤ MeasureTheory.lpNorm U (ENNReal.ofReal 2) μ) := by
  exact @_root_.SWEGaussianTiltControls.signed_observable_consumer

end SWECompanionAudit
