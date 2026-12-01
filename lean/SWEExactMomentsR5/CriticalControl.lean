module
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Tactic

@[expose] public section
set_option autoImplicit false
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal
namespace SWER5

theorem critical_exp_lintegral :
    ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp x) ∂(expMeasure 1) = ∞ := by
  change ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp x) ∂(volume.withDensity (exponentialPDF 1)) = ∞
  have hm : Measurable (exponentialPDF 1) := (measurable_exponentialPDFReal 1).ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul _ hm (by fun_prop)]
  have heq : (fun x : ℝ => exponentialPDF 1 x * ENNReal.ofReal (Real.exp x)) =
      (Ici (0:ℝ)).indicator (fun _ => (1:ℝ≥0∞)) := by
    funext x
    by_cases hx : 0 ≤ x
    · rw [exponentialPDF_of_nonneg hx, ← ENNReal.ofReal_mul (by positivity)]
      simp only [one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one]
      simp [hx]
    · rw [exponentialPDF_of_neg (lt_of_not_ge hx)]
      simp [hx]
  change ∫⁻ x : ℝ, exponentialPDF 1 x * ENNReal.ofReal (Real.exp x) = ∞
  rw [heq, lintegral_indicator measurableSet_Ici]
  simp

theorem critical_exp_not_integrable : ¬ Integrable (fun x : ℝ => Real.exp x) (expMeasure 1) := by
  intro h
  have hf := h.lintegral_lt_top
  rw [critical_exp_lintegral] at hf
  exact (lt_irrefl _ hf)

end SWER5

namespace SWER5
open Filter

theorem critical_probability : IsProbabilityMeasure (expMeasure 1) :=
  isProbabilityMeasure_expMeasure (by norm_num)

theorem critical_max_tail (t : ℝ) (ht : 0 ≤ t) :
    expMeasure 1 {x : ℝ | t < max x 0} = ENNReal.ofReal (Real.exp (-t)) := by
  letI : IsProbabilityMeasure (expMeasure 1) := critical_probability
  have heq : {x : ℝ | t < max x 0} = Ioi t := by
    ext x
    simp only [mem_setOf_eq, mem_Ioi, lt_max_iff]
    simp [not_lt.mpr ht]
  rw [heq, ← compl_Iic, measure_compl measurableSet_Iic (measure_ne_top _ _),
    measure_univ, ← ofReal_cdf, cdf_expMeasure_eq (by norm_num : (0:ℝ)<1)]
  simp only [ht, if_true, one_mul]
  have he : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (sub_nonneg.mpr he)]
  congr 1
  ring

theorem critical_max_lintegral :
    ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (max x 0)) ∂(expMeasure 1) = ∞ := by
  apply top_unique
  rw [← critical_exp_lintegral]
  exact lintegral_mono (fun x => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (le_max_left x 0)))

theorem critical_max_not_integrable :
    ¬ Integrable (fun x : ℝ => Real.exp (max x 0)) (expMeasure 1) := by
  intro h
  have hf := h.lintegral_lt_top
  rw [critical_max_lintegral] at hf
  exact lt_irrefl _ hf

/-- Actual nonnegative probability-law fixture, including every critical tail premise. -/
theorem critical_max_fixture :
    IsProbabilityMeasure (expMeasure 1) ∧
    Measurable (fun x : ℝ => max x 0) ∧
    (∀ x : ℝ, 0 ≤ max x 0) ∧
    (∀ t : ℝ, 0 ≤ t → expMeasure 1 {x : ℝ | t < max x 0} =
      ENNReal.ofReal (Real.exp (-t))) ∧
    ¬ Integrable (fun x : ℝ => Real.exp (max x 0)) (expMeasure 1) := by
  exact ⟨critical_probability, by fun_prop, fun x => le_max_right x 0,
    critical_max_tail, critical_max_not_integrable⟩

end SWER5

namespace SWER5

theorem critical_radius_square {R : ℝ} (hR : 0 < R) (x : ℝ) :
    R * (Real.sqrt (max x 0 / R))^2 = max x 0 := by
  rw [Real.sq_sqrt (div_nonneg (le_max_right x 0) hR.le)]
  field_simp

theorem critical_radius_tail {R : ℝ} (hR : 0 < R) (a : ℝ) (ha : 0 ≤ a) :
    expMeasure 1 {x : ℝ | a < Real.sqrt (max x 0/R)} =
      ENNReal.ofReal (Real.exp (-R*a^2)) := by
  have heq : {x : ℝ | a < Real.sqrt (max x 0/R)} =
      {x : ℝ | R*a^2 < max x 0} := by
    ext x
    simp only [mem_setOf_eq]
    have hs := critical_radius_square hR x
    have hn := Real.sqrt_nonneg (max x 0/R)
    constructor
    · intro h
      have hsq := (sq_lt_sq₀ ha hn).mpr h
      nlinarith
    · intro h
      apply (sq_lt_sq₀ ha hn).mp
      nlinarith
  rw [heq, critical_max_tail (R*a^2) (mul_nonneg hR.le (sq_nonneg a))]
  congr 2
  ring

theorem critical_radius_not_integrable {R : ℝ} (hR : 0 < R) :
    ¬ Integrable (fun x : ℝ => Real.exp (R*(Real.sqrt (max x 0/R))^2)) (expMeasure 1) := by
  simpa only [critical_radius_square hR] using critical_max_not_integrable

/-- Every natural radius premise holds, but the eta=0 integrability conclusion fails. -/
theorem critical_radius_fixture (R : ℝ) (hR : 0 < R) :
    IsProbabilityMeasure (expMeasure 1) ∧
    Measurable (fun x : ℝ => Real.sqrt (max x 0/R)) ∧
    (∀ x : ℝ, 0 ≤ Real.sqrt (max x 0/R)) ∧
    (∀ a : ℝ, 0 ≤ a → expMeasure 1 {x : ℝ | a < Real.sqrt (max x 0/R)} =
      ENNReal.ofReal (Real.exp (-R*a^2))) ∧
    ¬ Integrable (fun x : ℝ => Real.exp (R*(Real.sqrt (max x 0/R))^2)) (expMeasure 1) := by
  exact ⟨critical_probability, by fun_prop, fun x => Real.sqrt_nonneg _,
    critical_radius_tail hR, critical_radius_not_integrable hR⟩

/-- A purported critical extension with all genuine tail premises contradicts the concrete law. -/
theorem critical_extension_rejected
    (bad : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (rho : ℝ → ℝ),
      Measurable rho → (∀ x, 0 ≤ rho x) →
      (∀ a : ℝ, 0 ≤ a → μ {x | a < rho x} ≤ ENNReal.ofReal (Real.exp (-a^2))) →
      Integrable (fun x => Real.exp ((rho x)^2)) μ) : False := by
  letI : IsProbabilityMeasure (expMeasure 1) := critical_probability
  have htail (a : ℝ) (ha : 0 ≤ a) :
      expMeasure 1 {x : ℝ | a < Real.sqrt (max x 0)} ≤ ENNReal.ofReal (Real.exp (-a^2)) := by
    have h := critical_radius_tail (R:=1) (by norm_num) a ha
    simpa using h.le
  have hbad := bad (expMeasure 1) (fun x => Real.sqrt (max x 0))
    (by fun_prop) (fun x => Real.sqrt_nonneg _) htail
  have hn := critical_radius_not_integrable (R:=1) (by norm_num)
  exact hn (by simpa using hbad)

end SWER5
