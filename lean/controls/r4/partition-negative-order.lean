module
public import SWEExactMomentsR4.Partition
public import Mathlib.Tactic.NormNum

set_option autoImplicit false
@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped BigOperators
open SWEExactMomentsR4.Partition
namespace PartitionControl

def endpoints (i : ℕ) : ℝ := i

theorem endpoint_order (i : ℕ) : endpoints i ≤ endpoints (i + 1) := by
  simp only [endpoints, Nat.cast_add, Nat.cast_one]
  linarith

theorem sqrt_four : Real.sqrt (4 : ℝ) = 2 := by
  calc
    Real.sqrt (4 : ℝ) = Real.sqrt ((2 : ℝ) ^ 2) := by norm_num
    _ = 2 := Real.sqrt_sq (by norm_num)

/-- Nonunit total length2: the exact upper error contributes2*2=4. -/
theorem upper_consumer :
    (∑ i ∈ Finset.range 2, (endpoints (i + 1) - endpoints i) * Real.sqrt (4 + 0)) ≤
      (∫ _s in endpoints 0..endpoints 2, Real.sqrt (0 : ℝ)) +
        Real.sqrt (2 * 2 + 0) * (endpoints 2 - endpoints 0) :=
  upper_spectral_integral 2 endpoints (fun _ => 4) (fun _ => 0) 0 2
    (by norm_num) (by norm_num) (fun i _ => endpoint_order i)
    (fun _ _ => intervalIntegrable_const) (fun _ _ => by norm_num)
    (fun _ _ _ _ => by norm_num) (fun _ _ _ _ => by norm_num)

/-- Negative beta=-3 is retained. The positive error4 makes the comparison valid. -/
theorem lower_consumer :
    (∫ _s in endpoints 0..endpoints 2, Real.sqrt (1 : ℝ)) -
      Real.sqrt (4 + 2 * 0) * (endpoints 2 - endpoints 0) ≤
        ∑ i ∈ Finset.range 2, (endpoints (i + 1) - endpoints i) * Real.sqrt (max (-3 : ℝ) 0) :=
  lower_spectral_integral 2 endpoints (fun _ => -3) (fun _ => 1) 4 0
    (by norm_num) (by norm_num) (fun i _ => endpoint_order i)
    (fun _ _ => intervalIntegrable_const) (fun _ _ _ _ => by norm_num)
    (fun _ _ _ _ => by norm_num)

/-- The generic integral consumer admits n=0. -/
theorem empty_partition :
    (∑ i ∈ Finset.range 0, (endpoints (i + 1) - endpoints i) * (3 : ℝ)) ≤
      (∫ _s in endpoints 0..endpoints 0, (1 : ℝ)) + 7 * (endpoints 0 - endpoints 0) :=
  weighted_upper_integral 0 endpoints (fun _ => 3) (fun _ => 1) 7
    (fun i hi => (Nat.not_lt_zero i hi).elim) (fun _ _ => intervalIntegrable_const)
    (fun i hi => (Nat.not_lt_zero i hi).elim)

/-- Nondecreasing, rather than strictly increasing, endpoints suffice. -/
theorem zero_length_blocks :
    (∑ _i ∈ Finset.range 2, ((0 : ℝ) - 0) * 1) ≤ (∫ _s in (0 : ℝ)..0, (1 : ℝ)) + 0 * (0 - 0) :=
  weighted_upper_integral 2 (fun _ => 0) (fun _ => 1) (fun _ => 1) 0
    (fun _ _ => le_rfl) (fun _ _ => intervalIntegrable_const)
    (fun _ _ _ _ => by norm_num)

def reverseEndpoints (i : ℕ) : ℝ := -(i : ℝ)

theorem reversed_pointwise_bound (_s : ℝ) : (1 : ℝ) ≤ 2 + 0 := by norm_num

-- Constants are integrable and the global pointwise upper bound1<=2 holds,
-- but reversed endpoints make integral monotonicity false without horder.
example : (∑ i ∈ Finset.range 1, (reverseEndpoints (i + 1) - reverseEndpoints i) * (1 : ℝ)) ≤
    (∫ _s in reverseEndpoints 0..reverseEndpoints 1, (2 : ℝ)) := by
  norm_num [reverseEndpoints, Finset.sum_range_succ, intervalIntegral.integral_const, smul_eq_mul]

end PartitionControl
