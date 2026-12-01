module
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

@[expose] public section
set_option autoImplicit false

open MeasureTheory

namespace SWER5

/-- The one-dimensional Gaussian feature with the normalization used in the
product representation of the covariance. -/
noncomputable def gaussianFeature (a y : ℝ) : ℝ :=
  (4 * a / Real.pi) ^ (1 / 4 : ℝ) * Real.exp (-2 * a * y ^ 2)

/-- The Lebesgue convolution of the Gaussian feature with itself. -/
theorem gaussianFeature_convolution {a : ℝ} (ha : 0 < a) (v : ℝ) :
    (∫ y : ℝ, gaussianFeature a y * gaussianFeature a (v - y)) =
      Real.exp (-a * v ^ 2) := by
  let c : ℝ := 4 * a / Real.pi
  have hc : 0 < c := by dsimp [c]; positivity
  have hproduct (y : ℝ) :
      gaussianFeature a y * gaussianFeature a (v - y) =
        (Real.sqrt c * Real.exp (-a * v ^ 2)) *
          Real.exp (-(4 * a) * (y - v / 2) ^ 2) := by
    have hnorm : c ^ (1 / 4 : ℝ) * c ^ (1 / 4 : ℝ) = Real.sqrt c := by
      rw [← Real.rpow_add hc, Real.sqrt_eq_rpow]
      norm_num
    have hsquare :
        -2 * a * y ^ 2 + -2 * a * (v - y) ^ 2 =
          -a * v ^ 2 + -(4 * a) * (y - v / 2) ^ 2 := by ring
    change c ^ (1 / 4 : ℝ) * Real.exp (-2 * a * y ^ 2) *
      (c ^ (1 / 4 : ℝ) * Real.exp (-2 * a * (v - y) ^ 2)) = _
    calc
      _ = (c ^ (1 / 4 : ℝ) * c ^ (1 / 4 : ℝ)) *
          Real.exp (-2 * a * y ^ 2 + -2 * a * (v - y) ^ 2) := by
        rw [Real.exp_add]
        ring
      _ = _ := by rw [hnorm, hsquare, Real.exp_add]; ring
  have hshift :
      (∫ y : ℝ, Real.exp (-(4 * a) * (y - v / 2) ^ 2)) =
        Real.sqrt (Real.pi / (4 * a)) := by
    calc
      _ = ∫ y : ℝ, Real.exp (-(4 * a) * y ^ 2) := by
        simpa only [sub_eq_add_neg] using
          (integral_add_right_eq_self (μ := volume)
            (fun y : ℝ => Real.exp (-(4 * a) * y ^ 2)) (-(v / 2)))
      _ = _ := integral_gaussian (4 * a)
  have hrecip : Real.pi / (4 * a) = c⁻¹ := by
    dsimp [c]
    rw [inv_div]
  simp_rw [hproduct]
  rw [integral_const_mul, hshift, hrecip]
  calc
    Real.sqrt c * Real.exp (-a * v ^ 2) * Real.sqrt c⁻¹ =
        (Real.sqrt c * Real.sqrt c⁻¹) * Real.exp (-a * v ^ 2) := by ring
    _ = _ := by rw [← Real.sqrt_mul hc.le, mul_inv_cancel₀ hc.ne', Real.sqrt_one, one_mul]

end SWER5
