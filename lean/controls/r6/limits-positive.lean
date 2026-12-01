module
import SWEExactMomentsR6.LimitControls
import SWEExactMomentsR6.CutoffTransferControls
import SWEExactMomentsR6.AmplitudeScaling
set_option autoImplicit false
open Set Filter Topology SWER6Limits SWER6LimitControls SWER6CutoffControls SWER6Amplitude

example {A : Type*} (J : A → ℝ) : objectiveSup J = sSup (Set.range J) := rfl

example (θ κ δ t p : ℝ) : physicalRadius θ κ δ t p = (θ * ((p - 1) * t ^ δ)) ^ κ⁻¹ := rfl

example : ¬ ∃ f : BelowOne, nearObjective f = objectiveSup nearObjective := by
  exact SWER6LimitControls.nearObjective_not_attained

example :
    ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, 0 < R₀ ∧
      ∀ R : ℝ, R₀ ≤ R → ∀ p : ℝ, 2 ≤ p → |(1 : ℝ) - objectiveSup nearObjective| < ε := by
  exact SWER6LimitControls.nonattained_objective_uniform_consumer

example :
    Tendsto (cutoffSup optionalObjective) atTop (𝓝 (objectiveSup nearObjective)) := by
  exact SWER6LimitControls.distinct_class_exhaustion_consumer

example :
    ¬ ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R → ∀ p : ℝ, 2 ≤ p → |pointwiseOnly R p| < 1 / 2 := by
  exact SWER6LimitControls.pointwiseOnly_not_uniform

example : ¬ BddAbove (Set.range (fun x : ℝ => x)) := by
  exact SWER6LimitControls.unbounded_objective

example :
    ¬ Tendsto (cutoffSup cutoffZero) atTop (𝓝 (objectiveSup globalBinary)) := by
  exact SWER6LimitControls.missing_cofinal_limit_fails

example :
    Tendsto inverseRate atTop (𝓝 (objectiveSup zeroObjective)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, 0 < R₀ ∧
        ∀ R : ℝ, R₀ ≤ R → ∀ p : ℝ, 2 ≤ p →
          |inverseRate R - objectiveSup zeroObjective| < ε := by
  exact SWER6CutoffControls.inverse_error_consumer

example :
    ¬ Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 (objectiveSup zeroObjective)) := by
  exact SWER6CutoffControls.missing_error_decay_limit_fails

example :
    ¬ (Real.sqrt ((1 / 4 : ℝ) * (1 : ℝ) ^ (1 : ℝ)) *
        physicalRadius (1 / 4) (3 - 1 / 2) 1 1 5 ^ ((1 / 2) / 2 : ℝ) =
        physicalRadius (1 / 4) (3 - 1 / 2) 1 1 5 ^ (3 / 2 : ℝ)) := by
  exact SWER6Amplitude.normalization_factor_required

