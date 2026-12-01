module

public import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Tactic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
open MeasureTheory Real Set
open scoped NNReal Nat
namespace SWEExactMomentsR7.FactorialSeries

/-- A restricted actual Poisson probability is its restricted probability-mass series. -/
theorem poisson_restricted_hasSum (r : ℝ≥0) (s : Set ℕ) :
    HasSum (fun n : ℕ => if n ∈ s then exp (-(r : ℝ)) * (r : ℝ)^n / (n.factorial) else 0)
      ((ProbabilityTheory.poissonMeasure r).real s) := by
  classical
  have hs : MeasurableSet s := Set.to_countable s |>.measurableSet
  have hi : Integrable (s.indicator (fun _ : ℕ => (1 : ℝ)))
      (ProbabilityTheory.poissonMeasure r) := (integrable_const 1).indicator hs
  have h := ProbabilityTheory.hasSum_integral_poissonMeasure hi
  rw [integral_indicator_const 1 hs] at h
  simpa only [smul_eq_mul, mul_one, Set.indicator_apply, mul_ite, mul_one, mul_zero] using h

/-- Powered probability masses are dominated by the same actual probability, with convergence proved. -/
theorem poisson_restricted_rpow (r : ℝ≥0) (s : Set ℕ) (κ : ℝ) (hκ : 1 ≤ κ) :
    Summable (fun n : ℕ => if n ∈ s then
      (exp (-(r : ℝ)) * (r : ℝ)^n / (n.factorial)) ^ κ else 0) ∧
    (∑' n : ℕ, if n ∈ s then (exp (-(r : ℝ)) * (r : ℝ)^n / (n.factorial)) ^ κ else 0) ≤
      (ProbabilityTheory.poissonMeasure r).real s := by
  classical
  have hm (n : ℕ) : exp (-(r : ℝ)) * (r : ℝ)^n / (n.factorial) ≤ 1 := by
    rw [← ProbabilityTheory.poissonMeasure_real_singleton]
    have h := measureReal_mono (μ := ProbabilityTheory.poissonMeasure r)
      (show ({n} : Set ℕ) ⊆ Set.univ from Set.subset_univ _)
    simpa using h
  have hn (n : ℕ) : 0 ≤ (if n ∈ s then
      (exp (-(r : ℝ)) * (r : ℝ)^n / (n.factorial)) ^ κ else 0) := by
    split_ifs <;> positivity
  have hle (n : ℕ) : (if n ∈ s then
      (exp (-(r : ℝ)) * (r : ℝ)^n / (n.factorial)) ^ κ else 0) ≤
      (if n ∈ s then exp (-(r : ℝ)) * (r : ℝ)^n / (n.factorial) else 0) := by
    split_ifs
    · exact rpow_le_self_of_le_one (by positivity) (hm n) hκ
    · rfl
  have hsum := (poisson_restricted_hasSum r s).summable
  have hp := Summable.of_nonneg_of_le hn hle hsum
  exact ⟨hp, (Summable.tsum_le_tsum hle hp hsum).trans_eq (poisson_restricted_hasSum r s).tsum_eq⟩

end SWEExactMomentsR7.FactorialSeries
