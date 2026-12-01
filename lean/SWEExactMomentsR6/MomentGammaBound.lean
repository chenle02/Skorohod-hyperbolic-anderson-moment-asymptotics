module

public import SWEExactMomentsR6.WaveRoughBound
import Mathlib.Tactic

@[expose] public section
set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace SWEColored

private theorem gamma_ge_interval {s u : ℝ} (hs : 0 ≤ s) (hu : 0 < u) :
    Real.exp (-(u+1)) * u ^ s ≤ Real.Gamma (s+1) := by
  have hsp : 0 < s+1 := by linarith
  rw [Real.Gamma_eq_integral hsp, add_sub_cancel_right]
  let t := Icc u (u+1)
  have ht : t ⊆ Ioi 0 := fun _ hx => hu.trans_le hx.1
  let f (y : ℝ) := Real.exp (-y) * y ^ s
  let c := Real.exp (-(u+1)) * u ^ s
  have hf : IntegrableOn f (Ioi 0) := by
    simpa only [f, add_sub_cancel_right] using Real.GammaIntegral_convergent hsp
  calc
    c = ∫ _ in t, c := by
      have htlen : (volume : Measure ℝ).real t = 1 := by
        simp [t, Measure.real, Real.volume_Icc]
      rw [setIntegral_const, htlen, one_smul]
    _ ≤ ∫ y in t, f y := by
      have hi : IntegrableOn (fun _ : ℝ => c) t :=
        (continuous_const.continuousOn : ContinuousOn (fun _ : ℝ => c) t).integrableOn_compact isCompact_Icc
      refine setIntegral_mono_on hi (hf.mono_set ht) measurableSet_Icc fun y hy => ?_
      exact mul_le_mul (Real.exp_le_exp.2 (neg_le_neg hy.2)) (Real.rpow_le_rpow hu.le hy.1 hs)
        (Real.rpow_nonneg hu.le _) (Real.exp_pos _).le
    _ ≤ _ := by
      refine setIntegral_mono_set hf ?_ (Filter.Eventually.of_forall ht)
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi] with y hy
      exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hy.le _)

private theorem gamma_term_le_geometric {κ x : ℝ} (hκ : 1 ≤ κ) (hx : 0 < x) (n : ℕ) :
    x ^ n / Real.Gamma (κ * (n : ℝ) + 1) ≤
      Real.exp (2 * x ^ κ⁻¹ + 1) * (1 / 2 : ℝ) ^ n := by
  let u := 2 * x ^ κ⁻¹
  have hu : 0 < u := by dsimp [u]; positivity
  have hκp : 0 < κ := zero_lt_one.trans_le hκ
  have hs : 0 ≤ κ * (n : ℝ) := by positivity
  have hpow : u ^ (κ * (n : ℝ)) = (2 ^ κ) ^ n * x ^ n := by
    rw [Real.rpow_mul_natCast hu.le]
    have hbase : u ^ κ = 2 ^ κ * x := by
      change (2 * x ^ κ⁻¹) ^ κ = _
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hx.le _), ← Real.rpow_mul hx.le,
        inv_mul_cancel₀ hκp.ne', Real.rpow_one]
    rw [hbase, mul_pow]
  have htwo : (2 : ℝ) ^ n ≤ (2 ^ κ) ^ n := by
    apply pow_le_pow_left₀ (by norm_num)
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (2 : ℝ)) hκ
  have hgamma : Real.exp (-(u+1)) * ((2 : ℝ)^n * x^n) ≤
      Real.Gamma (κ * (n : ℝ) + 1) := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htwo (pow_nonneg hx.le _))
      (Real.exp_pos _).le).trans ?_
    rw [← hpow]
    exact gamma_ge_interval hs hu
  apply (div_le_iff₀ (Real.Gamma_pos_of_pos (by linarith))).2
  change x ^ n ≤ (Real.exp (u+1) * (1 / 2 : ℝ)^n) * Real.Gamma (κ * (n : ℝ) + 1)
  refine _root_.le_trans ?_ (mul_le_mul_of_nonneg_left hgamma (by positivity))
  apply le_of_eq
  have hcancel : (1 / 2 : ℝ)^n * 2^n = 1 := by rw [← mul_pow]; norm_num
  calc
    x ^ n = (Real.exp (u+1) * Real.exp (-(u+1))) *
      (((1 / 2 : ℝ)^n * 2^n) * x^n) := by rw [hcancel, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, one_mul]
    _ = _ := by ring

/-- An exponential majorant for the nonnegative Gamma series, obtained
directly from Euler's integral and a geometric series. -/
theorem gammaSeries_le_exp {κ x : ℝ} (hκ : 1 ≤ κ) (hx : 0 < x) :
    (∑' n : ℕ, ENNReal.ofReal (x ^ n / Real.Gamma (κ * (n : ℝ) + 1))) ≤
      ENNReal.ofReal (2 * Real.exp 1 * Real.exp (2 * x ^ κ⁻¹)) := by
  let u := 2 * x ^ κ⁻¹
  let g (n : ℕ) := Real.exp (u+1) * (1 / 2 : ℝ)^n
  have hg : Summable g := (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  calc
    _ ≤ ∑' n, ENNReal.ofReal (g n) :=
      ENNReal.tsum_le_tsum fun n => ENNReal.ofReal_le_ofReal (gamma_term_le_geometric hκ hx n)
    _ = _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => (by dsimp [g]; positivity)) hg]
      congr 1
      simp only [g, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
        (by norm_num : (1/2 : ℝ) < 1)]
      rw [Real.exp_add]
      norm_num
      ring

/-- The second inequality of (5.11), with explicit constants. -/
theorem momentGammaSeries_le_exp {a A c R : ℝ} (ha : a ∈ Ico (0 : ℝ) 1)
    (hA : 0 < A) (hc : 0 < c) (hR : 0 < R) :
    momentGammaSeries a A c R ≤
      ENNReal.ofReal (2 * Real.exp 1 * Real.exp (2 * (c * A) ^ ((3 - a)⁻¹) * R)) := by
  have hκ : 1 ≤ 3 - a := by linarith [ha.2]
  have hp : 0 < 3 - a := zero_lt_one.trans_le hκ
  have hx : 0 < c * A * R ^ (3 - a) := by positivity
  have he : (c * A * R ^ (3 - a)) ^ ((3 - a)⁻¹) = (c * A) ^ ((3 - a)⁻¹) * R := by
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hR.le _), ← Real.rpow_mul hR.le,
      mul_inv_cancel₀ hp.ne', Real.rpow_one]
  have h := gammaSeries_le_exp hκ hx
  rw [he, ← mul_assoc] at h
  exact h

end SWEColored
