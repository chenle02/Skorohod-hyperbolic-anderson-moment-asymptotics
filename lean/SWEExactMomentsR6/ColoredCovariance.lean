module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic

@[expose] public section
set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace SWEColored

/-- The Gaussian mixture density on the positive scale axis. -/
noncomputable def covarianceScaleDensity (ρ v a : ℝ) : ℝ :=
  a ^ (ρ / 2 - 1) * Real.exp (-(v ^ 2 * a)) / Real.Gamma (ρ / 2)

/-- The mixture over a full or truncated band of positive scales. -/
noncomputable def covarianceScaleIntegral (S : Set ℝ) (ρ v : ℝ) : ℝ≥0∞ :=
  ∫⁻ a in S, ENNReal.ofReal (covarianceScaleDensity ρ v a)

/-- The full scale mixture is integrable at every nonzero displacement. -/
theorem covarianceScaleDensity_integrable {ρ v : ℝ} (hρ : 0 < ρ) (hv : v ≠ 0) :
    IntegrableOn (covarianceScaleDensity ρ v) (Ioi 0) := by
  have hρ2 : 0 < ρ / 2 := by linarith
  have hv2 : 0 < v ^ 2 := sq_pos_of_ne_zero hv
  have hscaled : IntegrableOn (fun a : ℝ =>
      Real.exp (-(v ^ 2 * a)) * (v ^ 2 * a) ^ (ρ / 2 - 1)) (Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff (fun x =>
      Real.exp (-x) * x ^ (ρ / 2 - 1)) 0 hv2).2 (by
        simpa only [mul_zero] using Real.GammaIntegral_convergent hρ2)
  have hscaledMul : IntegrableOn (fun a : ℝ =>
      ((v ^ 2) ^ (ρ / 2 - 1) * Real.Gamma (ρ / 2))⁻¹ *
        (Real.exp (-(v ^ 2 * a)) * (v ^ 2 * a) ^ (ρ / 2 - 1))) (Ioi 0) :=
    hscaled.const_mul _
  refine hscaledMul.congr_fun ?_ measurableSet_Ioi
  intro a ha
  have ha0 : 0 ≤ a := (show 0 < a from ha).le
  simp only [covarianceScaleDensity]
  rw [Real.mul_rpow hv2.le ha0]
  have hpow : (v ^ 2) ^ (ρ / 2 - 1) ≠ 0 := (Real.rpow_pos_of_pos hv2 _).ne'
  have hgamma := (Real.Gamma_pos_of_pos hρ2).ne'
  field_simp

/-- The positive-scale Gamma mixture equals the Riesz power off the singular diagonal. -/
theorem covarianceScaleIntegral_eq_riesz {ρ v : ℝ} (hρ : 0 < ρ) (hv : v ≠ 0) :
    covarianceScaleIntegral (Ioi 0) ρ v = ENNReal.ofReal (|v| ^ (-ρ)) := by
  have hρ2 : 0 < ρ / 2 := by linarith
  have hv2 : 0 < v ^ 2 := sq_pos_of_ne_zero hv
  have hn : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Ioi 0)] covarianceScaleDensity ρ v :=
    (ae_restrict_mem measurableSet_Ioi).mono fun a ha => by
      have ha0 : 0 < a := ha
      unfold covarianceScaleDensity
      positivity
  rw [covarianceScaleIntegral,
    ← ofReal_integral_eq_lintegral_ofReal (covarianceScaleDensity_integrable hρ hv) hn]
  congr 1
  unfold covarianceScaleDensity
  rw [integral_div, Real.integral_rpow_mul_exp_neg_mul_Ioi hρ2 hv2,
    mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos hρ2).ne',
    one_div, ← Real.rpow_neg_eq_inv_rpow]
  rw [← sq_abs v, ← Real.rpow_natCast |v| 2, ← Real.rpow_mul (abs_nonneg v)]
  congr 1
  ring

/-- The full temporal-spatial covariance as the product of the positive-scale mixtures. -/
noncomputable def coloredCovariance (α β : ℝ) (q : ℝ × ℝ) : ℝ≥0∞ :=
  covarianceScaleIntegral (Ioi 0) β q.1 * covarianceScaleIntegral (Ioi 0) α q.2

/-- The full covariance has the published product Riesz form off the axes. -/
theorem coloredCovariance_eq_riesz {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (q : ℝ × ℝ) (ht : q.1 ≠ 0) (hx : q.2 ≠ 0) :
    coloredCovariance α β q = ENNReal.ofReal (|q.1| ^ (-β) * |q.2| ^ (-α)) := by
  rw [coloredCovariance, covarianceScaleIntegral_eq_riesz hβ ht,
    covarianceScaleIntegral_eq_riesz hα hx, ENNReal.ofReal_mul (by positivity)]

/-- The cutoff covariance uses both scale variables on the band [1/N,N]. -/
noncomputable def cutoffCovariance (α β : ℝ) (N : ℕ) (q : ℝ × ℝ) : ℝ≥0∞ :=
  let band : Set ℝ := Icc (1 / (N : ℝ)) (N : ℝ)
  covarianceScaleIntegral band β q.1 * covarianceScaleIntegral band α q.2

/-- Each cutoff scale mixture is finite, including at zero displacement. -/
theorem cutoffScaleIntegral_lt_top {N : ℕ} (hN : 2 ≤ N) (ρ v : ℝ) :
    covarianceScaleIntegral (Icc (1 / (N : ℝ)) (N : ℝ)) ρ v < ∞ := by
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hpos (a : ℝ) (ha : a ∈ Icc (1 / (N : ℝ)) (N : ℝ)) : 0 < a :=
    (one_div_pos.2 hN0).trans_le ha.1
  have hc : ContinuousOn (covarianceScaleDensity ρ v)
      (Icc (1 / (N : ℝ)) (N : ℝ)) := by
    unfold covarianceScaleDensity
    apply ContinuousOn.div_const
    refine (continuousOn_id.rpow_const fun a ha => Or.inl (hpos a ha).ne').mul ?_
    exact (Real.continuous_exp.comp ((continuous_const.mul continuous_id).neg)).continuousOn
  have hm : IntegrableOn (covarianceScaleDensity ρ v)
      (Icc (1 / (N : ℝ)) (N : ℝ)) := hc.integrableOn_Icc
  unfold covarianceScaleIntegral
  refine lt_of_le_of_lt (lintegral_mono fun a => ENNReal.ofReal_le_ofReal ?_)
    ((hasFiniteIntegral_iff_norm _).1 hm.2)
  rw [Real.norm_eq_abs]
  exact le_abs_self _

/-- The cutoff covariance is finite on the whole spacetime plane. -/
theorem cutoffCovariance_lt_top {N : ℕ} (hN : 2 ≤ N) (α β : ℝ) (q : ℝ × ℝ) :
    cutoffCovariance α β N q < ∞ :=
  ENNReal.mul_lt_top (cutoffScaleIntegral_lt_top hN β q.1)
    (cutoffScaleIntegral_lt_top hN α q.2)

/-- Restricting the scale bands can only lower the covariance. -/
theorem cutoffCovariance_le {N : ℕ} (hN : 2 ≤ N) (α β : ℝ) (q : ℝ × ℝ) :
    cutoffCovariance α β N q ≤ coloredCovariance α β q := by
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hband : Icc (1 / (N : ℝ)) (N : ℝ) ⊆ Ioi 0 :=
    fun _ ha => (one_div_pos.2 hN0).trans_le ha.1
  exact mul_le_mul' (lintegral_mono_set hband) (lintegral_mono_set hband)

/-- The discarded covariance is the difference of full and cutoff covariance. -/
noncomputable def covarianceTail (α β : ℝ) (N : ℕ) (q : ℝ × ℝ) : ℝ≥0∞ :=
  coloredCovariance α β q - cutoffCovariance α β N q

/-- The cutoff and discarded parts reassemble the full covariance. -/
theorem cutoff_add_covarianceTail {N : ℕ} (hN : 2 ≤ N) (α β : ℝ) (q : ℝ × ℝ) :
    cutoffCovariance α β N q + covarianceTail α β N q = coloredCovariance α β q := by
  exact add_tsub_cancel_of_le (cutoffCovariance_le hN α β q)


/-- The nonnegative scale mixture is measurable as a function of displacement. -/
theorem measurable_covarianceScaleIntegral (S : Set ℝ) (ρ : ℝ) :
    Measurable (covarianceScaleIntegral S ρ) := by
  classical
  have hp : Measurable (fun a : ℝ => a ^ (ρ / 2 - 1)) := by
    let b : ℝ := ρ / 2 - 1
    have hEq : (fun a : ℝ => a ^ b) = fun a =>
        if a = 0 then (0 : ℝ) ^ b else
          if 0 < a then Real.exp (Real.log a * b)
          else Real.exp (Real.log a * b) * Real.cos (b * Real.pi) := by
      funext a
      by_cases hzero : a = 0
      · simp [hzero]
      by_cases hpos : 0 < a
      · simp [hzero, hpos, Real.rpow_def_of_pos hpos]
      · have hneg : a < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hzero
        simp [hzero, hpos, Real.rpow_def_of_neg hneg]
    change Measurable (fun a : ℝ => a ^ b)
    rw [hEq]
    have hm : Measurable (fun a : ℝ => Real.exp (Real.log a * b)) := by fun_prop
    exact Measurable.ite (measurableSet_singleton 0) measurable_const
      (Measurable.ite (measurableSet_lt measurable_const measurable_id) hm (hm.mul_const _))
  unfold covarianceScaleIntegral
  refine Measurable.lintegral_prod_right ?_
  change Measurable (fun z : ℝ × ℝ => ENNReal.ofReal (covarianceScaleDensity ρ z.1 z.2))
  unfold covarianceScaleDensity
  exact (((hp.comp measurable_snd).mul (by fun_prop)).div_const _).ennreal_ofReal

/-- The full Riesz covariance is jointly measurable. -/
theorem measurable_coloredCovariance (α β : ℝ) : Measurable (coloredCovariance α β) :=
  ((measurable_covarianceScaleIntegral _ β).comp measurable_fst).mul
    ((measurable_covarianceScaleIntegral _ α).comp measurable_snd)

/-- The cutoff Riesz covariance is jointly measurable. -/
theorem measurable_cutoffCovariance (α β : ℝ) (N : ℕ) : Measurable (cutoffCovariance α β N) :=
  ((measurable_covarianceScaleIntegral _ β).comp measurable_fst).mul
    ((measurable_covarianceScaleIntegral _ α).comp measurable_snd)

/-- The discarded covariance is jointly measurable. -/
theorem measurable_covarianceTail (α β : ℝ) (N : ℕ) : Measurable (covarianceTail α β N) :=
  (measurable_coloredCovariance α β).sub (measurable_cutoffCovariance α β N)

end SWEColored
