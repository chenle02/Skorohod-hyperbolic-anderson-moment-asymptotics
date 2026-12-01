module

public import SWEExactMomentsR7.Weighted

@[expose] public section
noncomputable section
set_option autoImplicit false
open Real MeasureTheory
open scoped NNReal Nat
namespace SWEExactMomentsR7.FactorialSeries

/-- Total powered exponential series, from actual Poisson masses bounded by one. -/
theorem poisson_total_power_series (r : ℝ≥0) (κ : ℝ) (hκ : 1 ≤ κ) :
    Summable (fun k : ℕ => ((r:ℝ)^k/(k.factorial:ℝ))^κ) ∧
    (∑' k : ℕ, ((r:ℝ)^k/(k.factorial:ℝ))^κ) ≤ exp (κ*(r:ℝ)) := by
  have hp := poisson_restricted_rpow r Set.univ κ hκ
  simp only [Set.mem_univ, ite_true] at hp
  have he (k : ℕ) : exp (κ*(r:ℝ)) *
      (exp (-(r:ℝ))*(r:ℝ)^k/(k.factorial:ℝ))^κ = ((r:ℝ)^k/(k.factorial:ℝ))^κ := by
    rw [mul_div_assoc, mul_rpow (exp_pos _).le (by positivity), ← exp_mul,
      ← mul_assoc, ← exp_add]
    have hz : κ*(r:ℝ)+(-(r:ℝ))*κ=0 := by ring
    rw [hz,exp_zero,one_mul]
  have hs := (hp.1.hasSum.mul_left (exp (κ*(r:ℝ)))).congr_fun
    (g := fun k : ℕ => ((r:ℝ)^k/(k.factorial:ℝ))^κ) (fun k => (he k).symm)
  refine ⟨hs.summable, ?_⟩
  rw [hs.tsum_eq]
  have hm : (ProbabilityTheory.poissonMeasure r).real Set.univ = 1 := by simp
  have hb := hp.2
  rw [hm] at hb
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hb (exp_pos (κ*(r:ℝ))).le
end SWEExactMomentsR7.FactorialSeries
