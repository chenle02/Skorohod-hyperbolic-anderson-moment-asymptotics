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
public import SWEExactMomentsR6.LimitControls
set_option autoImplicit false
@[expose] public section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
universe u v
namespace SWECompanionAudit

noncomputable def SWER6Limits.objectiveSup {A : Type u} (J : A → ℝ) : ℝ := sSup (Set.range J)

noncomputable def SWER6Limits.cutoffSup {B : ℝ → Type u} (K : (N : ℝ) → B N → ℝ) (N : ℝ) : ℝ := sSup (Set.range (K N))

abbrev SWER6LimitControls.BelowOne := {x : ℝ // x < 1}

def SWER6LimitControls.nearObjective (f : SWER6LimitControls.BelowOne) : ℝ := f.val

def SWER6LimitControls.optionalObjective (_ : ℝ) (g : Option SWER6LimitControls.BelowOne) : ℝ := g.elim 0 SWER6LimitControls.nearObjective

noncomputable def SWER6LimitControls.pointwiseOnly (R p : ℝ) : ℝ := if R < p then 1 else 0

def SWER6LimitControls.globalBinary (f : Bool) : ℝ := if f then 1 else 0

def SWER6LimitControls.cutoffZero (_ : ℝ) (_ : Unit) : ℝ := 0

theorem SWER6LimitControls.nearObjective_bdd :
    (BddAbove (Set.range SWECompanionAudit.SWER6LimitControls.nearObjective)) := by
  exact @_root_.SWER6LimitControls.nearObjective_bdd

theorem SWER6LimitControls.nearObjective_sup :
    (SWECompanionAudit.SWER6Limits.objectiveSup SWECompanionAudit.SWER6LimitControls.nearObjective = 1) := by
  exact @_root_.SWER6LimitControls.nearObjective_sup

theorem SWER6LimitControls.nearObjective_not_attained :
    (¬∃ f, SWECompanionAudit.SWER6LimitControls.nearObjective f = SWECompanionAudit.SWER6Limits.objectiveSup SWECompanionAudit.SWER6LimitControls.nearObjective) := by
  exact @_root_.SWER6LimitControls.nearObjective_not_attained

theorem SWER6LimitControls.nonattained_objective_uniform_consumer :
    (∀ (ε : ℝ),
            0 < ε →
              ∃ R₀,
                0 < R₀ ∧
                  ∀ (R : ℝ),
                    R₀ ≤ R →
                      ∀ (p : ℝ), 2 ≤ p → |1 - SWECompanionAudit.SWER6Limits.objectiveSup SWECompanionAudit.SWER6LimitControls.nearObjective| < ε) := by
  exact @_root_.SWER6LimitControls.nonattained_objective_uniform_consumer

theorem SWER6LimitControls.nearObjective_nonconstant :
    (∃ f g, SWECompanionAudit.SWER6LimitControls.nearObjective f ≠ SWECompanionAudit.SWER6LimitControls.nearObjective g) := by
  exact @_root_.SWER6LimitControls.nearObjective_nonconstant

theorem SWER6LimitControls.distinct_class_exhaustion_consumer :
    (Filter.Tendsto
            (SWECompanionAudit.SWER6Limits.cutoffSup (B := fun N => Option SWECompanionAudit.SWER6LimitControls.BelowOne)
              SWECompanionAudit.SWER6LimitControls.optionalObjective)
            Filter.atTop (nhds (SWECompanionAudit.SWER6Limits.objectiveSup SWECompanionAudit.SWER6LimitControls.nearObjective))) := by
  exact @_root_.SWER6LimitControls.distinct_class_exhaustion_consumer

theorem SWER6LimitControls.pointwiseOnly_fixed_p :
    (∀ (p : ℝ),
            Filter.Tendsto (fun (R : ℝ) => SWECompanionAudit.SWER6LimitControls.pointwiseOnly R p) Filter.atTop (nhds 0)) := by
  exact @_root_.SWER6LimitControls.pointwiseOnly_fixed_p

theorem SWER6LimitControls.pointwiseOnly_not_uniform :
    (¬∃ R₀, ∀ (R : ℝ), R₀ ≤ R → ∀ (p : ℝ), 2 ≤ p → |SWECompanionAudit.SWER6LimitControls.pointwiseOnly R p| < 1 / 2) := by
  exact @_root_.SWER6LimitControls.pointwiseOnly_not_uniform

theorem SWER6LimitControls.unbounded_objective :
    (¬BddAbove (α := ℝ) (Set.range fun (x : ℝ) => x)) := by
  exact @_root_.SWER6LimitControls.unbounded_objective

theorem SWER6LimitControls.no_unbounded_sup_domination :
    (¬∀ (x : ℝ), x ≤ SWECompanionAudit.SWER6Limits.objectiveSup fun (y : ℝ) => y) := by
  exact @_root_.SWER6LimitControls.no_unbounded_sup_domination

theorem SWER6LimitControls.binary_sup :
    (SWECompanionAudit.SWER6Limits.objectiveSup SWECompanionAudit.SWER6LimitControls.globalBinary = 1) := by
  exact @_root_.SWER6LimitControls.binary_sup

theorem SWER6LimitControls.zero_cutoff_sup :
    (∀ (N : ℝ), SWECompanionAudit.SWER6Limits.cutoffSup (B := fun N => Unit) SWECompanionAudit.SWER6LimitControls.cutoffZero N = 0) := by
  exact @_root_.SWER6LimitControls.zero_cutoff_sup

theorem SWER6LimitControls.missing_cofinal_bridges :
    ((∀ (N : ℝ) (g : Unit) (ε : ℝ),
              0 < ε → ∃ f, SWECompanionAudit.SWER6LimitControls.cutoffZero N g - ε < SWECompanionAudit.SWER6LimitControls.globalBinary f) ∧
            (∀ (N M : ℝ),
                N ≤ M →
                  ∀ (g : Unit), ∃ h, SWECompanionAudit.SWER6LimitControls.cutoffZero N g ≤ SWECompanionAudit.SWER6LimitControls.cutoffZero M h) ∧
              ¬∀ (f : Bool),
                  ∀ᶠ (N : ℝ) in Filter.atTop,
                    ∃ g, SWECompanionAudit.SWER6LimitControls.cutoffZero N g = SWECompanionAudit.SWER6LimitControls.globalBinary f) := by
  exact @_root_.SWER6LimitControls.missing_cofinal_bridges

theorem SWER6LimitControls.missing_cofinal_limit_fails :
    (¬Filter.Tendsto (SWECompanionAudit.SWER6Limits.cutoffSup (B := fun N => Unit) SWECompanionAudit.SWER6LimitControls.cutoffZero)
              Filter.atTop (nhds (SWECompanionAudit.SWER6Limits.objectiveSup SWECompanionAudit.SWER6LimitControls.globalBinary))) := by
  exact @_root_.SWER6LimitControls.missing_cofinal_limit_fails

theorem SWER6LimitControls.shrinking_time_joint_scale :
    (∀ (n : ℝ),
            1 ≤ n →
              0 < 1 / n ∧
                2 ≤ n ^ 4 + 2 ∧
                  (n ^ 4 + 2 - 1) * (1 / n) ^ (3 : ℝ) = n + 1 / n ^ 3 ∧ n ≤ (n ^ 4 + 2 - 1) * (1 / n) ^ (3 : ℝ)) := by
  exact @_root_.SWER6LimitControls.shrinking_time_joint_scale

end SWECompanionAudit
