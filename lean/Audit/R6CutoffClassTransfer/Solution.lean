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
public import SWEExactMomentsR6.CutoffClassTransfer
set_option autoImplicit false
@[expose] public section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
universe u u_1 u_2 v
namespace SWECompanionAudit

noncomputable def SWER6Limits.objectiveSup {A : Type u} (J : A → ℝ) : ℝ := sSup (Set.range J)

noncomputable def SWER6Limits.cutoffSup {B : ℝ → Type u} (K : (N : ℝ) → B N → ℝ) (N : ℝ) : ℝ := sSup (Set.range (K N))

theorem SWER6CutoffTransfer.two_class_cutoff_to_uniform :
    (∀ {A : Type u_1} {B : ℝ → Type u_2} (J : A → ℝ) (K : (N : ℝ) → B N → ℝ) (l : ℝ → A → ℝ)
            (a : ℝ → ℝ → ℝ) (m : ℝ → ℝ) (c : ℝ → ℝ → ℝ) (e : ℝ → ℝ) (C : ℝ) (zeroControl : A),
            J zeroControl = 0 →
              ∀ (zeroCut : (N : ℝ) → B N),
                (∀ (f : A), Filter.Tendsto (fun (R : ℝ) => l R f) Filter.atTop (nhds (J f))) →
                  (∀ᶠ (R : ℝ) in Filter.atTop, m R ≤ C) →
                    (∀ (N : ℝ) (g : B N) (ε : ℝ), 0 < ε → ∃ f, K N g - ε < J f) →
                      Filter.Tendsto e Filter.atTop (nhds 0) →
                        (∀ (N : ℝ),
                            1 < N →
                              ∀ (η : ℝ),
                                0 < η →
                                  ∀ᶠ (R : ℝ) in Filter.atTop,
                                    c N R ≤ SWECompanionAudit.SWER6Limits.cutoffSup (B := B) K N + η) →
                          (∀ (N : ℝ), 1 < N → ∀ (R : ℝ), 0 < R → m R ≤ c N R + e N) →
                            (∀ᶠ (R : ℝ) in Filter.atTop, ∀ (p : ℝ), 2 ≤ p → a R p ≤ m R) →
                              (∀ (f : A), ∀ᶠ (R : ℝ) in Filter.atTop, ∀ (p : ℝ), 2 ≤ p → l R f ≤ a R p) →
                                BddAbove (Set.range J) ∧
                                  (0 ≤ SWECompanionAudit.SWER6Limits.objectiveSup J ∧ SWECompanionAudit.SWER6Limits.objectiveSup J ≤ C) ∧
                                    Filter.Tendsto m Filter.atTop (nhds (SWECompanionAudit.SWER6Limits.objectiveSup J)) ∧
                                      ∀ (ε : ℝ),
                                        0 < ε →
                                          ∃ R₀,
                                            0 < R₀ ∧
                                              ∀ (R : ℝ),
                                                R₀ ≤ R →
                                                  ∀ (p : ℝ), 2 ≤ p → |a R p - SWECompanionAudit.SWER6Limits.objectiveSup J| < ε) := by
  exact @_root_.SWER6CutoffTransfer.two_class_cutoff_to_uniform

end SWECompanionAudit
