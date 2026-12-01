import Mathlib
import SWEExactMomentsR7.RootNormalization

set_option autoImplicit false
noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology BigOperators Nat NNReal

/-- Prove that the logarithmic factorial remainder log(n!)-n*log(n)+n divided by n tends to zero. -/
theorem SWECompanionAudit.SWEExactMomentsR7Gamma.factorial_log_error_limit :
    (Filter.Tendsto (fun (n : ℕ) => (Real.log ↑n.factorial - ↑n * Real.log ↑n + ↑n) / ↑n) Filter.atTop
        (nhds 0)) := by
  exact @_root_.SWEExactMomentsR7Gamma.factorial_log_error_limit

/-- Bracket Gamma(y+1) between adjacent factorials when m<=y<=m+1 and m>=1. -/
theorem SWECompanionAudit.SWEExactMomentsR7Gamma.gamma_between_factorials :
    (∀ {y : ℝ} {m : ℕ},
        1 ≤ m →
          ↑m ≤ y →
            y ≤ ↑m + 1 → ↑m.factorial ≤ Real.Gamma (y + 1) ∧ Real.Gamma (y + 1) ≤ ↑(m + 1).factorial) := by
  exact @_root_.SWEExactMomentsR7Gamma.gamma_between_factorials

/-- Transport integer Stirling to an integer scale m(n), retaining convergence and vanishing logarithmic rounding-error hypotheses. -/
theorem SWECompanionAudit.SWEExactMomentsR7Gamma.scaled_factorial_log_limit :
    (∀ {b : ℝ},
        0 < b →
          ∀ (m : ℕ → ℕ),
            Filter.Tendsto m Filter.atTop Filter.atTop →
              Filter.Tendsto (fun (n : ℕ) => HDiv.hDiv (α := ℝ) ↑(m n) ↑n) Filter.atTop (nhds b) →
                Filter.Tendsto (fun (n : ℕ) => (HDiv.hDiv (α := ℝ) ↑(m n) ↑n - b) * Real.log ↑n)
                    Filter.atTop (nhds 0) →
                  Filter.Tendsto (fun (n : ℕ) => Real.log ↑(m n).factorial / ↑n - b * Real.log ↑n + b)
                    Filter.atTop (nhds (b * Real.log b))) := by
  exact @_root_.SWEExactMomentsR7Gamma.scaled_factorial_log_limit

/-- Prove that the relative floor error at scale b*n times log(n) tends to zero for b>0. -/
theorem SWECompanionAudit.SWEExactMomentsR7Gamma.floor_log_drift_limit :
    (∀ {b : ℝ},
        0 < b →
          Filter.Tendsto (fun (n : ℕ) => (HDiv.hDiv (α := ℝ) ↑⌊b * ↑n⌋₊ ↑n - b) * Real.log ↑n)
            Filter.atTop (nhds 0)) := by
  exact @_root_.SWEExactMomentsR7Gamma.floor_log_drift_limit

/-- Derive the scaled logarithmic Gamma rate b*log(b) by integer bracketing for every real b>0. -/
theorem SWECompanionAudit.SWEExactMomentsR7Gamma.gamma_scaled_log_limit :
    (∀ {b : ℝ},
        0 < b →
          Filter.Tendsto (fun (n : ℕ) => Real.log (Real.Gamma (b * ↑n + 1)) / ↑n - b * Real.log ↑n + b)
            Filter.atTop (nhds (b * Real.log b))) := by
  exact @_root_.SWEExactMomentsR7Gamma.gamma_scaled_log_limit

/-- Prove the normalized log Gamma/factorial ratio tends to b*log(b) for every real b>0. -/
theorem SWECompanionAudit.SWEExactMomentsR7Gamma.gamma_factorial_log_limit :
    (∀ {b : ℝ},
        0 < b →
          Filter.Tendsto
            (fun (n : ℕ) => (Real.log (Real.Gamma (b * ↑n + 1)) - b * Real.log ↑n.factorial) / ↑n)
            Filter.atTop (nhds (b * Real.log b))) := by
  exact @_root_.SWEExactMomentsR7Gamma.gamma_factorial_log_limit

/-- Prove the actual real-b Gamma/factorial nth-root limit b^b without assuming the target ratio asymptotic. -/
theorem SWECompanionAudit.SWEExactMomentsR7Gamma.gamma_factorial_root_limit :
    (∀ {b : ℝ},
        0 < b →
          Filter.Tendsto
            (fun (n : ℕ) => (Real.Gamma (b * ↑n + 1) / HPow.hPow (α := ℝ) (↑n.factorial) b) ^ ((1 : ℝ) / (n : ℝ)))
            Filter.atTop (nhds (b ^ b))) := by
  exact @_root_.SWEExactMomentsR7Gamma.gamma_factorial_root_limit
