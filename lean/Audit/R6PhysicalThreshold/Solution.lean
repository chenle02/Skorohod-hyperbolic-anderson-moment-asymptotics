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
public import SWEExactMomentsR6.PhysicalThreshold
set_option autoImplicit false
@[expose] public section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
universe u v
namespace SWECompanionAudit

noncomputable def SWER6Limits.physicalRadius (θ κ δ t p : ℝ) : ℝ := (θ * ((p - 1) * t ^ δ)) ^ κ⁻¹

theorem SWER6Limits.physicalRadius_factor :
    (∀ (θ κ δ t p : ℝ),
            0 < θ →
              0 < t → 2 ≤ p → SWECompanionAudit.SWER6Limits.physicalRadius θ κ δ t p = θ ^ κ⁻¹ * (p - 1) ^ κ⁻¹ * t ^ (δ / κ)) := by
  exact @_root_.SWER6Limits.physicalRadius_factor

theorem SWER6Limits.joint_scale_threshold :
    (∀ (θ κ δ : ℝ),
            0 < θ →
              0 < κ →
                ∀ (R₀ : ℝ),
                  0 < R₀ →
                    ∃ M,
                      0 < M ∧
                        ∀ (t p : ℝ),
                          0 < t → 2 ≤ p → M ≤ (p - 1) * t ^ δ → R₀ ≤ SWECompanionAudit.SWER6Limits.physicalRadius θ κ δ t p) := by
  exact @_root_.SWER6Limits.joint_scale_threshold

theorem SWER6Limits.uniform_to_physical_joint :
    (∀ (a : ℝ → ℝ → ℝ) (D θ κ δ : ℝ),
            0 < θ →
              0 < κ →
                (∀ (ε : ℝ), 0 < ε → ∃ R₀, 0 < R₀ ∧ ∀ (R : ℝ), R₀ ≤ R → ∀ (p : ℝ), 2 ≤ p → |a R p - D| < ε) →
                  ∀ (ε : ℝ),
                    0 < ε →
                      ∃ M,
                        0 < M ∧
                          ∀ (t p : ℝ),
                            0 < t →
                              2 ≤ p →
                                M ≤ (p - 1) * t ^ δ → |a (SWECompanionAudit.SWER6Limits.physicalRadius θ κ δ t p) p - D| < ε) := by
  exact @_root_.SWER6Limits.uniform_to_physical_joint

end SWECompanionAudit
