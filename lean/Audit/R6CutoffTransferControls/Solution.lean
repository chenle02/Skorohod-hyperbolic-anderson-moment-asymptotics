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
public import SWEExactMomentsR6.CutoffTransferControls
set_option autoImplicit false
@[expose] public section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
universe u v
namespace SWECompanionAudit

noncomputable def SWER6Limits.objectiveSup {A : Type u} (J : A → ℝ) : ℝ := sSup (Set.range J)

def SWER6CutoffControls.zeroObjective (_ : Unit) : ℝ := 0

noncomputable def SWER6CutoffControls.inverseRate (R : ℝ) : ℝ := 1 / R

theorem SWER6CutoffControls.zeroObjective_sup :
    (SWECompanionAudit.SWER6Limits.objectiveSup SWECompanionAudit.SWER6CutoffControls.zeroObjective = 0) := by
  exact @_root_.SWER6CutoffControls.zeroObjective_sup

theorem SWER6CutoffControls.inverse_error_consumer :
    (Filter.Tendsto SWECompanionAudit.SWER6CutoffControls.inverseRate Filter.atTop
              (nhds (SWECompanionAudit.SWER6Limits.objectiveSup SWECompanionAudit.SWER6CutoffControls.zeroObjective)) ∧
            ∀ (ε : ℝ),
              0 < ε →
                ∃ R₀,
                  0 < R₀ ∧
                    ∀ (R : ℝ),
                      R₀ ≤ R →
                        ∀ (p : ℝ),
                          2 ≤ p →
                            |SWECompanionAudit.SWER6CutoffControls.inverseRate R -
                                  SWECompanionAudit.SWER6Limits.objectiveSup SWECompanionAudit.SWER6CutoffControls.zeroObjective| <
                              ε) := by
  exact @_root_.SWER6CutoffControls.inverse_error_consumer

theorem SWER6CutoffControls.nonvanishing_error_other_inputs :
    ((∀ (f : Unit),
              Filter.Tendsto (fun (x : ℝ) => 0) Filter.atTop (nhds (SWECompanionAudit.SWER6CutoffControls.zeroObjective f))) ∧
            (∀ (f : Unit), ∀ᶠ (R : ℝ) in Filter.atTop, (0 : ℝ) ≤ 1) ∧
              (∀ᶠ (R : ℝ) in Filter.atTop, (1 : ℝ) ≤ 1) ∧
                (∀ (N : ℝ), 1 < N → 0 ≤ SWECompanionAudit.SWER6Limits.objectiveSup SWECompanionAudit.SWER6CutoffControls.zeroObjective) ∧
                  (∀ (N : ℝ), 1 < N → ∀ (η : ℝ), 0 < η → ∀ᶠ (R : ℝ) in Filter.atTop, 0 ≤ 0 + η) ∧
                    ∀ (N : ℝ), 1 < N → ∀ (R : ℝ), 0 < R → (1 : ℝ) ≤ 0 + 1) := by
  exact @_root_.SWER6CutoffControls.nonvanishing_error_other_inputs

theorem SWER6CutoffControls.nonvanishing_error_not_zero :
    (¬Filter.Tendsto (fun (x : ℝ) => (1 : ℝ)) Filter.atTop (nhds 0)) := by
  exact @_root_.SWER6CutoffControls.nonvanishing_error_not_zero

theorem SWER6CutoffControls.missing_error_decay_limit_fails :
    (¬Filter.Tendsto (fun (x : ℝ) => 1) Filter.atTop
              (nhds (SWECompanionAudit.SWER6Limits.objectiveSup SWECompanionAudit.SWER6CutoffControls.zeroObjective))) := by
  exact @_root_.SWER6CutoffControls.missing_error_decay_limit_fails

theorem SWER6CutoffControls.missing_error_decay_uniform_fails :
    (¬∀ (ε : ℝ),
              0 < ε →
                ∃ R₀,
                  0 < R₀ ∧
                    ∀ (R : ℝ),
                      R₀ ≤ R →
                        ∀ (p : ℝ),
                          2 ≤ p → |1 - SWECompanionAudit.SWER6Limits.objectiveSup SWECompanionAudit.SWER6CutoffControls.zeroObjective| < ε) := by
  exact @_root_.SWER6CutoffControls.missing_error_decay_uniform_fails

end SWECompanionAudit
