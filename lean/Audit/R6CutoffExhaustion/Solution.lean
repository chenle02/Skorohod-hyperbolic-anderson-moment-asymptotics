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
public import SWEExactMomentsR6.CutoffExhaustion
set_option autoImplicit false
@[expose] public section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
universe u u_1 u_2 v
namespace SWECompanionAudit

noncomputable def SWER6Limits.objectiveSup {A : Type u} (J : A → ℝ) : ℝ := sSup (Set.range J)

noncomputable def SWER6Limits.cutoffSup {B : ℝ → Type u} (K : (N : ℝ) → B N → ℝ) (N : ℝ) : ℝ := sSup (Set.range (K N))

theorem SWER6Limits.cutoff_control_le_global :
    (∀ {A : Type u_1} {B : ℝ → Type u_2} (J : A → ℝ) (K : (N : ℝ) → B N → ℝ),
            BddAbove (Set.range J) →
              (∀ (N : ℝ) (g : B N) (ε : ℝ), 0 < ε → ∃ f, K N g - ε < J f) →
                ∀ (N : ℝ) (g : B N), K N g ≤ SWECompanionAudit.SWER6Limits.objectiveSup J) := by
  exact @_root_.SWER6Limits.cutoff_control_le_global

theorem SWER6Limits.cutoff_sup_le_global :
    (∀ {A : Type u_1} {B : ℝ → Type u_2} (J : A → ℝ) (K : (N : ℝ) → B N → ℝ),
            BddAbove (Set.range J) →
              ∀ (zeroCut : (N : ℝ) → B N),
                (∀ (N : ℝ) (g : B N) (ε : ℝ), 0 < ε → ∃ f, K N g - ε < J f) →
                  ∀ (N : ℝ), SWECompanionAudit.SWER6Limits.cutoffSup (B := B) K N ≤ SWECompanionAudit.SWER6Limits.objectiveSup J) := by
  exact @_root_.SWER6Limits.cutoff_sup_le_global

theorem SWER6Limits.cutoff_exhaustion :
    (∀ {A : Type u_1} {B : ℝ → Type u_2} (J : A → ℝ) (K : (N : ℝ) → B N → ℝ),
            (Set.range J).Nonempty →
              BddAbove (Set.range J) →
                ∀ (zeroCut : (N : ℝ) → B N),
                  (∀ (N : ℝ), K N (zeroCut N) = 0) →
                    (∀ (N : ℝ) (g : B N) (ε : ℝ), 0 < ε → ∃ f, K N g - ε < J f) →
                      (∀ (N M : ℝ), N ≤ M → ∀ (g : B N), ∃ h, K N g ≤ K M h) →
                        (∀ (f : A), ∀ᶠ (N : ℝ) in Filter.atTop, ∃ g, K N g = J f) →
                          (∀ (N : ℝ),
                              BddAbove (Set.range (K N)) ∧
                                0 ≤ SWECompanionAudit.SWER6Limits.cutoffSup (B := B) K N ∧
                                  SWECompanionAudit.SWER6Limits.cutoffSup (B := B) K N ≤ SWECompanionAudit.SWER6Limits.objectiveSup J) ∧
                            Monotone (SWECompanionAudit.SWER6Limits.cutoffSup (B := B) K) ∧
                              Filter.Tendsto (SWECompanionAudit.SWER6Limits.cutoffSup (B := B) K) Filter.atTop
                                (nhds (SWECompanionAudit.SWER6Limits.objectiveSup J))) := by
  exact @_root_.SWER6Limits.cutoff_exhaustion

end SWECompanionAudit
