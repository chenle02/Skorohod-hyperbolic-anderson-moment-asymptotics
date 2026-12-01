module

public import SWEExactMomentsR6.CutoffPotentialRegularity
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic

@[expose] public section
set_option autoImplicit false

open MeasureTheory Set SWER5
open scoped ENNReal Polynomial

namespace SWEColored

private theorem exists_gaussian_derivative_polynomial (j : ℕ) :
    ∃ P : ℝ[X], iteratedDeriv j (gaussianFeature 1) =
      fun y => P.eval y * Real.exp (-2 * y ^ 2) := by
  induction j with
  | zero =>
    refine ⟨Polynomial.C ((4 * 1 / Real.pi) ^ (1 / 4 : ℝ)), ?_⟩
    rw [iteratedDeriv_zero]
    exact funext fun y => by simp only [gaussianFeature, Polynomial.eval_C, mul_one]
  | succ j ih =>
    obtain ⟨P, hP⟩ := ih
    refine ⟨P.derivative + P * (Polynomial.C (-4) * Polynomial.X), ?_⟩
    rw [iteratedDeriv_succ, hP]
    funext y
    have hquad : HasDerivAt (fun z : ℝ => -2 * z ^ 2) (-4 * y) y := by
      convert ((hasDerivAt_id y).pow 2).const_mul (-2 : ℝ) using 1
      · simp [id]
      · simp [id]
        ring_nf
    change deriv ((fun z => P.eval z) * fun z => Real.exp (-2 * z ^ 2)) y = _
    rw [((P.hasDerivAt y).mul hquad.exp).deriv]
    simp
    ring_nf

private theorem integrable_polynomial_mul_gaussian (P : ℝ[X]) :
    Integrable (fun y : ℝ => P.eval y * Real.exp (-4 * y ^ 2)) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    refine (hP.add hQ).congr (ae_of_all _ fun y => ?_)
    change P.eval y * _ + Q.eval y * _ = (P + Q).eval y * _
    rw [Polynomial.eval_add, add_mul]
  | monomial n c =>
    have h : Integrable (fun y : ℝ => y ^ n * Real.exp (-4 * y ^ 2)) := by
      simpa only [Real.rpow_natCast] using
        (integrable_rpow_mul_exp_neg_mul_sq (b := (4 : ℝ)) (by norm_num)
          (s := (n : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) n]))
    simpa only [Polynomial.eval_monomial, ← mul_assoc] using h.const_mul c

private theorem integrable_sq_gaussian_derivative_one (j : ℕ) :
    Integrable (fun y : ℝ => |iteratedDeriv j (gaussianFeature 1) y| ^ 2) := by
  obtain ⟨P, hP⟩ := exists_gaussian_derivative_polynomial j
  convert integrable_polynomial_mul_gaussian (P ^ 2) using 1
  rw [hP]
  funext y
  rw [sq_abs, mul_pow, Polynomial.eval_pow, pow_two (Real.exp _), ← Real.exp_add]
  congr 2
  ring

private theorem gaussian_derivative_scale (j : ℕ) {a : ℝ} (ha : 0 < a) (y : ℝ) :
    iteratedDeriv j (gaussianFeature a) y =
      (a ^ (1 / 4 : ℝ) * Real.sqrt a ^ j) *
        iteratedDeriv j (gaussianFeature 1) (Real.sqrt a * y) := by
  have hscale : gaussianFeature a =
      fun z => a ^ (1 / 4 : ℝ) * gaussianFeature 1 (Real.sqrt a * z) := by
    funext z
    unfold gaussianFeature
    rw [show 4 * a / Real.pi = a * (4 * 1 / Real.pi) by ring,
      Real.mul_rpow ha.le (by positivity), mul_assoc]
    congr 2
    rw [mul_pow, Real.sq_sqrt ha.le]
    ring_nf
  have hdiff : ContDiff ℝ (j : WithTop ℕ∞) (gaussianFeature 1) := by
    unfold gaussianFeature
    fun_prop
  rw [hscale, iteratedDeriv_const_mul_field, iteratedDeriv_comp_const_mul hdiff]
  exact (mul_assoc _ _ _).symm

private theorem gaussian_derivative_sq_integral (j : ℕ) {a : ℝ} (ha : 0 < a) (t : ℝ) :
    Integrable (fun y : ℝ => |iteratedDeriv j (gaussianFeature a) (t - y)| ^ 2) ∧
      (∫ y : ℝ, |iteratedDeriv j (gaussianFeature a) (t - y)| ^ 2) =
        a ^ j * ∫ y : ℝ, |iteratedDeriv j (gaussianFeature 1) y| ^ 2 := by
  let c := Real.sqrt a
  let f (y : ℝ) := |iteratedDeriv j (gaussianFeature 1) y| ^ 2
  have hc : 0 < c := Real.sqrt_pos.2 ha
  have hcoeff : (a ^ (1 / 4 : ℝ) * c ^ j) ^ 2 = c * a ^ j := by
    rw [mul_pow, ← Real.rpow_mul_natCast ha.le, show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num,
      ← Real.sqrt_eq_rpow, ← pow_mul, mul_comm j 2, pow_mul, Real.sq_sqrt ha.le]
  have he (y : ℝ) : |iteratedDeriv j (gaussianFeature a) (t - y)| ^ 2 =
      (c * a ^ j) * f (c * (t - y)) := by
    rw [gaussian_derivative_scale j ha, abs_mul, mul_pow, sq_abs, hcoeff]
  simp_rw [he]
  refine ⟨(((integrable_sq_gaussian_derivative_one j).comp_mul_left' hc.ne').comp_sub_left t).const_mul _, ?_⟩
  rw [integral_const_mul, integral_sub_left_eq_self (fun y => f (c*y)) volume t,
    Measure.integral_comp_mul_left, smul_eq_mul, abs_of_nonneg (inv_nonneg.2 hc.le)]
  calc
    (c * a ^ j) * (c⁻¹ * ∫ y, f y) = (c * c⁻¹) * (a ^ j * ∫ y, f y) := by ring_nf
    _ = _ := by rw [mul_inv_cancel₀ hc.ne', one_mul]

private abbrev CutoffCoordinate := Ioi (0 : ℝ) × ℝ

private def scaleBand (N : ℕ) : Set (Ioi (0 : ℝ)) :=
  Subtype.val ⁻¹' Icc (1 / (N : ℝ)) (N : ℝ)

private noncomputable def cutoffCoordinateVolume (N : ℕ) : Measure CutoffCoordinate :=
  (((volume : Measure ℝ).comap Subtype.val).restrict (scaleBand N)).prod volume

private noncomputable def weightedDerivativeSq (ρ : ℝ) (j : ℕ) (t : ℝ)
    (q : CutoffCoordinate) : ℝ :=
  scaleWeight ρ q.1 * |iteratedDeriv j (gaussianFeature q.1) (t - q.2)| ^ 2

private theorem continuous_scaleWeight (ρ : ℝ) :
    Continuous (scaleWeight ρ) :=
  (continuous_subtype_val.rpow_const fun a => Or.inl a.property.ne').div_const _

private theorem scaleWeight_nonneg' {ρ : ℝ} (hρ : 0 < ρ) (a : Ioi (0 : ℝ)) :
    0 ≤ scaleWeight ρ a :=
  div_nonneg (Real.rpow_nonneg a.property.le _) (Real.Gamma_pos_of_pos (by linarith)).le

private theorem continuous_derivative_shift (j : ℕ) (t : ℝ) :
    Continuous (fun q : CutoffCoordinate => iteratedDeriv j (gaussianFeature q.1) (t - q.2)) :=
  (continuous_iteratedDeriv_gaussianFeature j).comp
    (continuous_fst.prodMk (continuous_const.sub continuous_snd))

private theorem measurable_weightedDerivativeSq (ρ : ℝ) (j : ℕ) (t : ℝ) :
    Measurable (fun q => ENNReal.ofReal (weightedDerivativeSq ρ j t q)) :=
  (((continuous_scaleWeight ρ).comp continuous_fst).mul
    ((continuous_derivative_shift j t).abs.pow 2)).measurable.ennreal_ofReal

private noncomputable def unitDerivativeSqIntegral (j : ℕ) : ℝ :=
  ∫ y : ℝ, |iteratedDeriv j (gaussianFeature 1) y| ^ 2

private noncomputable def scaleMoment (ρ : ℝ) (N j : ℕ) : ℝ :=
  ∫ a in Icc (1 / (N : ℝ)) (N : ℝ), a ^ j * (a ^ (ρ / 2 - 1) / Real.Gamma (ρ / 2))

private theorem scaleMoment_nonneg {ρ : ℝ} (hρ : 0 < ρ) {N : ℕ} (hN : 2 ≤ N) (j : ℕ) :
    0 ≤ scaleMoment ρ N j := by
  apply setIntegral_nonneg measurableSet_Icc
  intro a ha
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hap : 0 < a := (one_div_pos.2 hNpos).trans_le ha.1
  exact mul_nonneg (pow_nonneg hap.le _) (scaleWeight_nonneg' hρ ⟨a, hap⟩)

private theorem lintegral_scaleMoment {ρ : ℝ} (hρ : 0 < ρ) {N : ℕ} (hN : 2 ≤ N) (j : ℕ) :
    (∫⁻ a : Ioi (0 : ℝ), ENNReal.ofReal ((a : ℝ) ^ j * scaleWeight ρ a)
      ∂((volume : Measure ℝ).comap Subtype.val).restrict (scaleBand N)) =
        ENNReal.ofReal (scaleMoment ρ N j) := by
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  let s := Icc (1 / (N : ℝ)) (N : ℝ)
  have hs : s ⊆ Ioi (0 : ℝ) := fun _ ha => (one_div_pos.2 hNpos).trans_le ha.1
  have himage : Subtype.val '' scaleBand N = s := by
    ext a
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact hb
    · intro ha
      exact ⟨⟨a, hs ha⟩, ha, rfl⟩
  let f (a : ℝ) := a ^ j * (a ^ (ρ / 2 - 1) / Real.Gamma (ρ / 2))
  change (∫⁻ a : Ioi (0 : ℝ), ENNReal.ofReal (f a)
    ∂((volume : Measure ℝ).comap Subtype.val).restrict (scaleBand N)) = _
  rw [setLIntegral_subtype measurableSet_Ioi (scaleBand N) (fun a => ENNReal.ofReal (f a)), himage]
  have hc : ContinuousOn f s := by
    have hr : ContinuousOn (fun a : ℝ => a ^ (ρ / 2 - 1)) s :=
      continuousOn_id.rpow_const fun a ha => Or.inl (hs ha).ne'
    exact (continuous_id.pow j).continuousOn.mul (hr.div_const _)
  have hf : IntegrableOn f s := hc.integrableOn_compact isCompact_Icc
  have hn : 0 ≤ᵐ[volume.restrict s] f := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := s) measurableSet_Icc] with a ha
    exact mul_nonneg (pow_nonneg (hs ha).le _) (scaleWeight_nonneg' hρ ⟨a, hs ha⟩)
  exact (ofReal_integral_eq_lintegral_ofReal hf hn).symm

private theorem lintegral_weightedDerivativeSq {ρ : ℝ} (hρ : 0 < ρ) {N : ℕ} (hN : 2 ≤ N)
    (j : ℕ) (t : ℝ) :
    (∫⁻ q, ENNReal.ofReal (weightedDerivativeSq ρ j t q) ∂cutoffCoordinateVolume N) =
      ENNReal.ofReal (unitDerivativeSqIntegral j) * ENNReal.ofReal (scaleMoment ρ N j) := by
  unfold cutoffCoordinateVolume
  rw [lintegral_prod _ (measurable_weightedDerivativeSq ρ j t).aemeasurable]
  calc
    _ = ∫⁻ a : Ioi (0 : ℝ), ENNReal.ofReal (unitDerivativeSqIntegral j) *
        ENNReal.ofReal ((a : ℝ) ^ j * scaleWeight ρ a)
        ∂((volume : Measure ℝ).comap Subtype.val).restrict (scaleBand N) := by
      apply lintegral_congr
      intro a
      simp_rw [weightedDerivativeSq, ENNReal.ofReal_mul (scaleWeight_nonneg' hρ a)]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← ofReal_integral_eq_lintegral_ofReal (gaussian_derivative_sq_integral j a.property t).1
          (Filter.Eventually.of_forall fun _ => sq_nonneg _),
        (gaussian_derivative_sq_integral j a.property t).2]
      rw [ENNReal.ofReal_mul (pow_nonneg a.property.le _),
        ENNReal.ofReal_mul (pow_nonneg a.property.le _)]
      change _ * (_ * ENNReal.ofReal (unitDerivativeSqIntegral j)) = _
      ac_rfl
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_scaleMoment hρ hN j]

private theorem measurable_cutoffFeatureDerivative (j k : ℕ) (t : UnitTime) (x : ℝ) :
    Measurable (cutoffFeatureDerivative j k t x) :=
  (((continuous_derivative_shift j t).comp continuous_fst).mul
    ((continuous_derivative_shift k x).comp continuous_snd)).measurable

private theorem lintegral_cutoffDerivative_sq {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {N : ℕ} (hN : 2 ≤ N) (j k : ℕ) (t : UnitTime) (x : ℝ) :
    (∫⁻ e, ENNReal.ofReal (cutoffFeatureDerivative j k t x e ^ 2)
      ∂cutoffFeatureMeasure α β N) = ENNReal.ofReal (cutoffFeatureDerivativeNormSq α β N j k) := by
  have hw : Measurable (fun e : FeatureIndex =>
      ENNReal.ofReal (scaleWeight β e.1.1 * scaleWeight α e.2.1)) :=
    ((((continuous_scaleWeight β).comp continuous_fst).comp continuous_fst).mul
      (((continuous_scaleWeight α).comp continuous_fst).comp continuous_snd)).measurable.ennreal_ofReal
  have hsq : Measurable (fun e => ENNReal.ofReal (cutoffFeatureDerivative j k t x e ^ 2)) :=
    ((measurable_cutoffFeatureDerivative j k t x).pow_const 2).ennreal_ofReal
  have : LocallyCompactSpace (Ioi (0 : ℝ)) := isOpen_Ioi.locallyCompactSpace
  have : IsFiniteMeasureOnCompacts ((volume : Measure ℝ).comap
      (Subtype.val : Ioi (0 : ℝ) → ℝ)) :=
    IsFiniteMeasureOnCompacts.comap' (volume : Measure ℝ) continuous_subtype_val
      (MeasurableEmbedding.subtype_coe measurableSet_Ioi)
  have : SigmaFinite (cutoffCoordinateVolume N) := by
    unfold cutoffCoordinateVolume
    infer_instance
  have hμ : featureVolume.restrict (cutoffFeatureSet N) =
      (cutoffCoordinateVolume N).prod (cutoffCoordinateVolume N) := by
    let ν : Measure (Ioi (0 : ℝ)) := (volume : Measure ℝ).comap Subtype.val
    let s : Set CutoffCoordinate := scaleBand N ×ˢ univ
    have hs : cutoffFeatureSet N = s ×ˢ s := by
      ext e
      simp [cutoffFeatureSet, s, scaleBand]
    rw [hs, featureVolume, ← Measure.prod_restrict]
    change ((ν.prod volume).restrict s).prod ((ν.prod volume).restrict s) = _
    rw [show (ν.prod volume).restrict s = cutoffCoordinateVolume N from
      (Measure.restrict_prod_eq_prod_univ (scaleBand N)).symm]
  rw [cutoffFeatureMeasure, featureMeasure,
    restrict_withDensity (measurableSet_cutoffFeatureSet N), hμ,
    lintegral_withDensity_eq_lintegral_mul _ hw hsq]
  calc
    _ = ∫⁻ e : FeatureIndex,
          ENNReal.ofReal (weightedDerivativeSq β j t e.1) *
            ENNReal.ofReal (weightedDerivativeSq α k x e.2)
          ∂(cutoffCoordinateVolume N).prod (cutoffCoordinateVolume N) := by
      apply lintegral_congr
      intro e
      have ht := scaleWeight_nonneg' hβ e.1.1
      have hx := scaleWeight_nonneg' hα e.2.1
      simp only [Pi.mul_apply, cutoffFeatureDerivative, weightedDerivativeSq, sq_abs]
      rw [← ENNReal.ofReal_mul (mul_nonneg ht hx), ← ENNReal.ofReal_mul (mul_nonneg ht (sq_nonneg _))]
      congr 1
      ring_nf
    _ = _ := by
      rw [lintegral_prod_mul (measurable_weightedDerivativeSq β j t).aemeasurable
        (measurable_weightedDerivativeSq α k x).aemeasurable,
        lintegral_weightedDerivativeSq hβ hN, lintegral_weightedDerivativeSq hα hN]
      have hu (m : ℕ) : 0 ≤ unitDerivativeSqIntegral m := integral_nonneg fun _ => sq_nonneg _
      rw [cutoffFeatureDerivativeNormSq]
      change _ = ENNReal.ofReal
        (unitDerivativeSqIntegral j * unitDerivativeSqIntegral k * scaleMoment β N j * scaleMoment α N k)
      rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (hu j) (hu k)) (scaleMoment_nonneg hβ hN j)),
        ENNReal.ofReal_mul (mul_nonneg (hu j) (hu k)), ENNReal.ofReal_mul (hu j)]
      ac_rfl

/-- Lemma 5.3 and (5.2) for all mixed Gaussian derivatives on the cutoff band. -/
theorem cutoffFeatureDerivativeNorms : CutoffFeatureDerivativeNorms := by
  intro α β hα hβ N hN j k t x
  let f := cutoffFeatureDerivative j k t x
  let μ := cutoffFeatureMeasure α β N
  have hf : Measurable f := measurable_cutoffFeatureDerivative j k t x
  have hsq : (∫⁻ e, ENNReal.ofReal (f e ^ 2) ∂μ) =
      ENNReal.ofReal (cutoffFeatureDerivativeNormSq α β N j k) :=
    lintegral_cutoffDerivative_sq hα.1 hβ.1 hN j k t x
  have hn : 0 ≤ᵐ[μ] fun e => f e ^ 2 := Filter.Eventually.of_forall fun _ => sq_nonneg _
  have hfin : (∫⁻ e, ENNReal.ofReal (f e ^ 2) ∂μ) < ∞ := hsq.trans_lt ENNReal.ofReal_lt_top
  have hi : Integrable (fun e => f e ^ 2) μ :=
    ⟨(hf.pow_const 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hn).2 hfin⟩
  have h : MemLp f 2 μ := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2 hi
  refine ⟨h, ?_⟩
  change ‖h.toLp f‖ ^ 2 = _
  rw [Lp.norm_toLp, toReal_eLpNorm,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [← one_div (2 : ℝ), ← Real.sqrt_eq_rpow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
    integral_eq_lintegral_of_nonneg_ae hn hi.aestronglyMeasurable, hsq]
  have hu (m : ℕ) : 0 ≤ unitDerivativeSqIntegral m := integral_nonneg fun _ => sq_nonneg _
  exact ENNReal.toReal_ofReal
    (mul_nonneg (mul_nonneg (mul_nonneg (hu j) (hu k)) (scaleMoment_nonneg hβ.1 hN j))
      (scaleMoment_nonneg hα.1 hN k))

end SWEColored
