import Mathlib
import SWEExactMomentsR4.Partition

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Finset Filter Metric Topology
open scoped ENNReal MeasureTheory BigOperators Topology

/-- Original: SWEExactMomentsR4.Partition.weighted_upper_integral; SWEExactMomentsR4/Partition.lean:15. -/
theorem SWECompanionAudit.SWEExactMomentsR4.Partition.weighted_upper_integral :
  (∀ (n : ℕ) (a rate : ℕ → ℝ) (f : ℝ → ℝ) (delta : ℝ),
          (∀ i < n, a i ≤ a (i + 1)) →
            (∀ i < n, IntervalIntegrable f MeasureTheory.MeasureSpace.volume (a i) (a (i + 1))) →
              (∀ i < n, ∀ s ∈ Set.Icc (a i) (a (i + 1)), rate i ≤ f s + delta) →
                ∑ i ∈ Finset.range n, (a (i + 1) - a i) * rate i ≤
                  (∫ (s : ℝ) in a 0..a n, f s) + delta * (a n - a 0)) :=
  @_root_.SWEExactMomentsR4.Partition.weighted_upper_integral

/-- Original: SWEExactMomentsR4.Partition.integral_lower_weighted; SWEExactMomentsR4/Partition.lean:48. -/
theorem SWECompanionAudit.SWEExactMomentsR4.Partition.integral_lower_weighted :
  (∀ (n : ℕ) (a rate : ℕ → ℝ) (f : ℝ → ℝ) (delta : ℝ),
          (∀ i < n, a i ≤ a (i + 1)) →
            (∀ i < n, IntervalIntegrable f MeasureTheory.MeasureSpace.volume (a i) (a (i + 1))) →
              (∀ i < n, ∀ s ∈ Set.Icc (a i) (a (i + 1)), f s - delta ≤ rate i) →
                (∫ (s : ℝ) in a 0..a n, f s) - delta * (a n - a 0) ≤
                  ∑ i ∈ Finset.range n, (a (i + 1) - a i) * rate i) :=
  @_root_.SWEExactMomentsR4.Partition.integral_lower_weighted

/-- Original: SWEExactMomentsR4.Partition.upper_spectral_integral; SWEExactMomentsR4/Partition.lean:62. -/
theorem SWECompanionAudit.SWEExactMomentsR4.Partition.upper_spectral_integral :
  (∀ (n : ℕ) (a frozen : ℕ → ℝ) (lam : ℝ → ℝ) (eta omega : ℝ),
          0 ≤ eta →
            0 ≤ omega →
              (∀ i < n, a i ≤ a (i + 1)) →
                (∀ i < n,
                    IntervalIntegrable (ε := ℝ) (fun s => √(lam s)) MeasureTheory.MeasureSpace.volume (a i)
                      (a (i + 1))) →
                  (∀ i < n, 0 ≤ frozen i) →
                    (∀ i < n, ∀ s ∈ Set.Icc (a i) (a (i + 1)), 0 ≤ lam s) →
                      (∀ i < n, ∀ s ∈ Set.Icc (a i) (a (i + 1)), frozen i ≤ lam s + 2 * omega) →
                        ∑ i ∈ Finset.range n, (a (i + 1) - a i) * √(frozen i + eta) ≤
                          (∫ (s : ℝ) in a 0..a n, √(lam s)) + √(2 * omega + eta) * (a n - a 0)) :=
  @_root_.SWEExactMomentsR4.Partition.upper_spectral_integral

/-- Original: SWEExactMomentsR4.Partition.lower_spectral_integral; SWEExactMomentsR4/Partition.lean:82. -/
theorem SWECompanionAudit.SWEExactMomentsR4.Partition.lower_spectral_integral :
  (∀ (n : ℕ) (a beta : ℕ → ℝ) (lam : ℝ → ℝ) (epsilon omega : ℝ),
          0 ≤ epsilon →
            0 ≤ omega →
              (∀ i < n, a i ≤ a (i + 1)) →
                (∀ i < n,
                    IntervalIntegrable (ε := ℝ) (fun s => √(lam s)) MeasureTheory.MeasureSpace.volume (a i)
                      (a (i + 1))) →
                  (∀ i < n, ∀ s ∈ Set.Icc (a i) (a (i + 1)), 0 ≤ lam s) →
                    (∀ i < n, ∀ s ∈ Set.Icc (a i) (a (i + 1)), lam s ≤ beta i + epsilon + 2 * omega) →
                      (∫ (s : ℝ) in a 0..a n, √(lam s)) - √(epsilon + 2 * omega) * (a n - a 0) ≤
                        ∑ i ∈ Finset.range n, (a (i + 1) - a i) * √(Max.max (beta i) 0)) :=
  @_root_.SWEExactMomentsR4.Partition.lower_spectral_integral
