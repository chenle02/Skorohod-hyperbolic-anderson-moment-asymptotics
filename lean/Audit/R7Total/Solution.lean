import Mathlib
import SWEExactMomentsR7.Total

set_option autoImplicit false
noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology BigOperators Nat NNReal

/-- Prove summability and the exp(kappa*r) bound for the total powered factorial series from actual Poisson masses, for kappa>=1. -/
theorem SWECompanionAudit.SWEExactMomentsR7.FactorialSeries.poisson_total_power_series :
    (∀ (r : NNReal) (κ : ℝ),
        1 ≤ κ →
          (Summable (α := ℝ) fun k => ((r : ℝ) ^ k / (k.factorial : ℝ)) ^ κ) ∧
            ∑' (k : ℕ), ((r : ℝ) ^ k / (k.factorial : ℝ)) ^ κ ≤ Real.exp (κ * ↑r)) := by
  exact @_root_.SWEExactMomentsR7.FactorialSeries.poisson_total_power_series
