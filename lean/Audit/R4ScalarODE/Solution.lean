import Mathlib
import SWEExactMomentsR4.ScalarODE

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Finset Filter Metric Topology
open scoped ENNReal MeasureTheory BigOperators Topology

/-- Original: SWEExactMomentsR4.ScalarODE.nonneg_of_deriv_add_mul_nonneg; SWEExactMomentsR4/ScalarODE.lean:15. -/
theorem SWECompanionAudit.SWEExactMomentsR4.ScalarODE.nonneg_of_deriv_add_mul_nonneg :
  (∀ {f p : ℝ → ℝ} {a b c : ℝ},
          ContinuousOn f (Set.Icc a b) →
            (∀ x ∈ Set.Ioo a b, HasDerivAt f (p x) x) →
              (∀ x ∈ Set.Ioo a b, 0 ≤ p x + c * f x) → 0 ≤ f a → ∀ t ∈ Set.Icc a b, 0 ≤ f t) :=
  @_root_.SWEExactMomentsR4.ScalarODE.nonneg_of_deriv_add_mul_nonneg

/-- Original: SWEExactMomentsR4.ScalarODE.cosh_lower_of_second_order; SWEExactMomentsR4/ScalarODE.lean:43. -/
theorem SWECompanionAudit.SWEExactMomentsR4.ScalarODE.cosh_lower_of_second_order :
  (∀ {q p r : ℝ → ℝ} {a b c : ℝ},
          ContinuousOn q (Set.Icc a b) →
            ContinuousOn p (Set.Icc a b) →
              (∀ x ∈ Set.Ioo a b, HasDerivAt q (p x) x) →
                (∀ x ∈ Set.Ioo a b, HasDerivAt p (r x) x) →
                  (∀ x ∈ Set.Ioo a b, c ^ 2 * q x ≤ r x) →
                    0 ≤ p a → ∀ t ∈ Set.Icc a b, q a * Real.cosh (c * (t - a)) ≤ q t) :=
  @_root_.SWEExactMomentsR4.ScalarODE.cosh_lower_of_second_order

/-- Original: SWEExactMomentsR4.ScalarODE.exp_upper_of_deriv_le; SWEExactMomentsR4/ScalarODE.lean:92. -/
theorem SWECompanionAudit.SWEExactMomentsR4.ScalarODE.exp_upper_of_deriv_le :
  (∀ {f p : ℝ → ℝ} {a b c : ℝ},
          ContinuousOn f (Set.Icc a b) →
            (∀ x ∈ Set.Ioo a b, HasDerivAt f (p x) x) →
              (∀ x ∈ Set.Ioo a b, p x ≤ c * f x) → ∀ t ∈ Set.Icc a b, f t ≤ f a * Real.exp (c * (t - a))) :=
  @_root_.SWEExactMomentsR4.ScalarODE.exp_upper_of_deriv_le

/-- Original: SWEExactMomentsR4.ScalarODE.cosh_lower_with_positive_part; SWEExactMomentsR4/ScalarODE.lean:121. -/
theorem SWECompanionAudit.SWEExactMomentsR4.ScalarODE.cosh_lower_with_positive_part :
  (∀ {q p r : ℝ → ℝ} {a b R beta : ℝ},
          ContinuousOn q (Set.Icc a b) →
            ContinuousOn p (Set.Icc a b) →
              (∀ x ∈ Set.Ioo a b, HasDerivAt q (p x) x) →
                (∀ x ∈ Set.Ioo a b, HasDerivAt p (r x) x) →
                  (∀ x ∈ Set.Ioo a b, R ^ 2 * beta * q x ≤ r x) →
                    (∀ x ∈ Set.Icc a b, 0 ≤ p x) →
                      ∀ t ∈ Set.Icc a b, q a * Real.cosh (R * √(Max.max beta 0) * (t - a)) ≤ q t) :=
  @_root_.SWEExactMomentsR4.ScalarODE.cosh_lower_with_positive_part
