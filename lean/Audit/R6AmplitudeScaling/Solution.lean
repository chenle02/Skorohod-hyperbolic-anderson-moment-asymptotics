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
public import SWEExactMomentsR6.AmplitudeScaling
set_option autoImplicit false
@[expose] public section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
universe u v
namespace SWECompanionAudit

noncomputable def SWER6Limits.physicalRadius (θ κ δ t p : ℝ) : ℝ := (θ * ((p - 1) * t ^ δ)) ^ κ⁻¹

theorem SWER6Amplitude.physicalRadius_pos :
    (∀ (θ κ δ t p : ℝ), 0 < θ → 0 < t → 2 ≤ p → 0 < SWECompanionAudit.SWER6Limits.physicalRadius θ κ δ t p) := by
  exact @_root_.SWER6Amplitude.physicalRadius_pos

theorem SWER6Amplitude.physicalRadius_power :
    (∀ (θ κ δ t p : ℝ),
            0 < θ → 0 < κ → 0 < t → 2 ≤ p → SWECompanionAudit.SWER6Limits.physicalRadius θ κ δ t p ^ κ = θ * ((p - 1) * t ^ δ)) := by
  exact @_root_.SWER6Amplitude.physicalRadius_power

theorem SWER6Amplitude.amplitude_identity :
    (∀ (θ α δ t p : ℝ),
            0 < θ →
              α < 3 →
                0 < t →
                  2 ≤ p →
                    √(θ * t ^ δ) * SWECompanionAudit.SWER6Limits.physicalRadius θ (3 - α) δ t p ^ (α / 2) =
                      SWECompanionAudit.SWER6Limits.physicalRadius θ (3 - α) δ t p ^ (3 / 2 : ℝ) / √(p - 1)) := by
  exact @_root_.SWER6Amplitude.amplitude_identity

theorem SWER6Amplitude.normalization_factor_required :
    (¬√(1 / 4 * 1 ^ (1 : ℝ)) * SWECompanionAudit.SWER6Limits.physicalRadius (1 / 4) (3 - 1 / 2) 1 1 5 ^ (1 / 2 / 2 : ℝ) =
              SWECompanionAudit.SWER6Limits.physicalRadius (1 / 4) (3 - 1 / 2) 1 1 5 ^ (3 / 2 : ℝ)) := by
  exact @_root_.SWER6Amplitude.normalization_factor_required

end SWECompanionAudit
