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
public import SWEExactMomentsR6.UniformLimits
set_option autoImplicit false
@[expose] public section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
universe u u_1 v
namespace SWECompanionAudit

noncomputable def SWER6Limits.objectiveSup {A : Type u} (J : A → ℝ) : ℝ := sSup (Set.range J)

theorem SWER6Limits.objective_le_of_rates :
    (∀ {A : Type u_1} (J : A → ℝ) (l : ℝ → A → ℝ) (m : ℝ → ℝ) (C : ℝ),
            (∀ (f : A), Filter.Tendsto (fun (R : ℝ) => l R f) Filter.atTop (nhds (J f))) →
              (∀ (f : A), ∀ᶠ (R : ℝ) in Filter.atTop, l R f ≤ m R) →
                (∀ᶠ (R : ℝ) in Filter.atTop, m R ≤ C) → ∀ (f : A), J f ≤ C) := by
  exact @_root_.SWER6Limits.objective_le_of_rates

theorem SWER6Limits.objective_bounded_nonempty :
    (∀ {A : Type u_1} (J : A → ℝ) (l : ℝ → A → ℝ) (m : ℝ → ℝ) (C : ℝ) (zeroControl : A),
            J zeroControl = 0 →
              (∀ (f : A), Filter.Tendsto (fun (R : ℝ) => l R f) Filter.atTop (nhds (J f))) →
                (∀ (f : A), ∀ᶠ (R : ℝ) in Filter.atTop, l R f ≤ m R) →
                  (∀ᶠ (R : ℝ) in Filter.atTop, m R ≤ C) →
                    BddAbove (Set.range J) ∧
                      (Set.range J).Nonempty ∧ 0 ≤ SWECompanionAudit.SWER6Limits.objectiveSup J ∧ SWECompanionAudit.SWER6Limits.objectiveSup J ≤ C) := by
  exact @_root_.SWER6Limits.objective_bounded_nonempty

theorem SWER6Limits.uniform_real_p_threshold :
    (∀ {A : Type u_1} (J : A → ℝ) (l : ℝ → A → ℝ) (a : ℝ → ℝ → ℝ) (b : ℝ → ℝ),
            (Set.range J).Nonempty →
              BddAbove (Set.range J) →
                (∀ (f : A), Filter.Tendsto (fun (R : ℝ) => l R f) Filter.atTop (nhds (J f))) →
                  Filter.Tendsto b Filter.atTop (nhds (SWECompanionAudit.SWER6Limits.objectiveSup J)) →
                    (∀ᶠ (R : ℝ) in Filter.atTop, ∀ (p : ℝ), 2 ≤ p → a R p ≤ b R) →
                      (∀ (f : A), ∀ᶠ (R : ℝ) in Filter.atTop, ∀ (p : ℝ), 2 ≤ p → l R f ≤ a R p) →
                        ∀ (ε : ℝ),
                          0 < ε →
                            ∃ R₀,
                              0 < R₀ ∧
                                ∀ (R : ℝ),
                                  R₀ ≤ R → ∀ (p : ℝ), 2 ≤ p → |a R p - SWECompanionAudit.SWER6Limits.objectiveSup J| < ε) := by
  exact @_root_.SWER6Limits.uniform_real_p_threshold

theorem SWER6Limits.rough_to_uniform_real_p :
    (∀ {A : Type u_1} (J : A → ℝ) (l : ℝ → A → ℝ) (a : ℝ → ℝ → ℝ) (b : ℝ → ℝ) (C : ℝ) (zeroControl : A),
            J zeroControl = 0 →
              (∀ (f : A), Filter.Tendsto (fun (R : ℝ) => l R f) Filter.atTop (nhds (J f))) →
                (∀ᶠ (R : ℝ) in Filter.atTop, a R 2 ≤ C) →
                  Filter.Tendsto b Filter.atTop (nhds (SWECompanionAudit.SWER6Limits.objectiveSup J)) →
                    (∀ᶠ (R : ℝ) in Filter.atTop, ∀ (p : ℝ), 2 ≤ p → a R p ≤ b R) →
                      (∀ (f : A), ∀ᶠ (R : ℝ) in Filter.atTop, ∀ (p : ℝ), 2 ≤ p → l R f ≤ a R p) →
                        BddAbove (Set.range J) ∧
                          (0 ≤ SWECompanionAudit.SWER6Limits.objectiveSup J ∧ SWECompanionAudit.SWER6Limits.objectiveSup J ≤ C) ∧
                            ∀ (ε : ℝ),
                              0 < ε →
                                ∃ R₀,
                                  0 < R₀ ∧
                                    ∀ (R : ℝ),
                                      R₀ ≤ R → ∀ (p : ℝ), 2 ≤ p → |a R p - SWECompanionAudit.SWER6Limits.objectiveSup J| < ε) := by
  exact @_root_.SWER6Limits.rough_to_uniform_real_p

end SWECompanionAudit
