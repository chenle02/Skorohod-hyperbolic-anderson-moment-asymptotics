module

public import SWEExactMomentsR7.Total
@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Filter
open scoped Topology BigOperators NNReal
namespace SWEExactMomentsR7.FactorialSeries

/-- The actual powered factorial series is summable with its sharp exponential upper bound. -/
theorem factorial_series_upper {q κ z : ℝ} (hq : 0 < q) (hκ : 1 ≤ κ) (hz : 0 ≤ z) :
    Summable (fun n : ℕ => q ^ n / (Nat.factorial n : ℝ) ^ κ * z ^ n) ∧
    (∑' n : ℕ, q ^ n / (Nat.factorial n : ℝ) ^ κ * z ^ n) ≤
      Real.exp (κ * (q * z) ^ (1 / κ)) := by
  have hk : κ ≠ 0 := by linarith
  have hx : 0 ≤ q * z := mul_nonneg hq.le hz
  let r : ℝ≥0 := ⟨(q * z) ^ (1 / κ), Real.rpow_nonneg hx _⟩
  have hr : (r : ℝ) ^ κ = q * z := by
    have hrval : (r : ℝ) = (q * z) ^ (1 / κ) := rfl
    rw [hrval, one_div]
    exact Real.rpow_inv_rpow hx hk
  have he (n : ℕ) : (((r : ℝ) ^ n / (Nat.factorial n : ℝ)) ^ κ) =
      q ^ n / (Nat.factorial n : ℝ) ^ κ * z ^ n := by
    rw [Real.div_rpow (pow_nonneg (NNReal.coe_nonneg r) n) (by positivity), ← Real.rpow_pow_comm (NNReal.coe_nonneg r) κ n,
      hr, mul_pow]
    ring
  have ht := SWEExactMomentsR7.FactorialSeries.poisson_total_power_series r κ hκ
  simp_rw [he] at ht
  exact ht

end SWEExactMomentsR7.FactorialSeries
