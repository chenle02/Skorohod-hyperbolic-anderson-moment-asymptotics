module

public import SWEExactMomentsR6.WaveCutoffControls
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

@[expose] public section
set_option autoImplicit false

open MeasureTheory Set Filter SWER5
open scoped ContDiff Topology Interval

namespace SWEColored

private theorem integral_curve_difference {E : Type*} [MeasurableSpace E]
    {μ : Measure E} [SFinite μ] {F F' : ℝ → E → ℝ} {a b C : ℝ}
    (hmeas : Measurable (Function.uncurry F'))
    (hder : ∀ x e, HasDerivAt (fun y => F y e) (F' x e) x)
    (hcont : ∀ e, Continuous (fun x => F' x e))
    (ha : Integrable (F a) μ) (hb : Integrable (F b) μ)
    (hi : ∀ x ∈ uIcc a b, Integrable (F' x) μ)
    (hbound : ∀ x ∈ uIcc a b, (∫ e, ‖F' x e‖ ∂μ) ≤ C) :
    (∫ e, F b e ∂μ) - (∫ e, F a e ∂μ) = ∫ x in a..b, ∫ e, F' x e ∂μ := by
  let ν := (volume : Measure ℝ).restrict (uIoc a b)
  have hmeasInner : Measurable (fun x => ∫ e, ‖F' x e‖ ∂μ) :=
    (hmeas.norm.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
  have hiNorm : Integrable (fun x => ∫ e, ‖F' x e‖ ∂μ) ν := by
    have hC : Integrable (fun _ : ℝ => C) ν :=
      integrableOn_const (C := C) (by rw [Real.volume_uIoc]; exact ENNReal.ofReal_ne_top)
    refine hC.mono' hmeasInner.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_uIoc] with x hx
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact hbound x (uIoc_subset_uIcc hx)
  have hprod : Integrable (Function.uncurry F') (ν.prod μ) :=
    (integrable_prod_iff hmeas.aestronglyMeasurable).2 ⟨
      (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_uIoc).mono
        (fun x hx => hi x (uIoc_subset_uIcc hx)), hiNorm⟩
  rw [← integral_sub hb ha, intervalIntegral_integral_swap hprod]
  apply integral_congr_ae
  exact Eventually.of_forall fun e =>
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hder x e)
      ((hcont e).intervalIntegrable a b)).symm

private theorem abs_integral_curve_sub_le {E : Type*} [MeasurableSpace E]
    {μ : Measure E} [SFinite μ] {F F' : ℝ → E → ℝ} {a b C : ℝ}
    (hmeas : Measurable (Function.uncurry F'))
    (hder : ∀ x e, HasDerivAt (fun y => F y e) (F' x e) x)
    (hcont : ∀ e, Continuous (fun x => F' x e))
    (ha : Integrable (F a) μ) (hb : Integrable (F b) μ)
    (hi : ∀ x ∈ uIcc a b, Integrable (F' x) μ)
    (hbound : ∀ x ∈ uIcc a b, (∫ e, ‖F' x e‖ ∂μ) ≤ C) :
    |(∫ e, F b e ∂μ) - (∫ e, F a e ∂μ)| ≤ C * |b - a| := by
  rw [integral_curve_difference hmeas hder hcont ha hb hi hbound, ← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  exact (norm_integral_le_integral_norm _).trans (hbound x (uIoc_subset_uIcc hx))

private theorem smooth_parameter_integral_of_norm_bounds {E : Type*} [MeasurableSpace E]
    {μ : Measure E} [SFinite μ] (F : ℕ → ℝ → E → ℝ)
    (hmeas : ∀ n, Measurable (Function.uncurry (F n)))
    (hder : ∀ n x e, HasDerivAt (fun y => F n y e) (F (n + 1) x e) x)
    (hcont : ∀ n e, Continuous (fun x => F n x e))
    (hi : ∀ n x, Integrable (F n x) μ)
    (hbound : ∀ n, ∃ C ≥ 0, ∀ x, (∫ e, ‖F n x e‖ ∂μ) ≤ C) :
    ContDiff ℝ ∞ (fun x : ℝ => ∫ e, F 0 x e ∂μ) := by
  let G (n : ℕ) (x : ℝ) := ∫ e, F n x e ∂μ
  have hdiff (n : ℕ) (a b : ℝ) : G n b - G n a = ∫ x in a..b, G (n + 1) x := by
    obtain ⟨C, _, hC⟩ := hbound (n+1)
    exact integral_curve_difference (hmeas (n+1)) (hder n) (hcont (n+1))
      (hi n a) (hi n b) (fun x _ => hi (n+1) x) (fun x _ => hC x)
  have hGcont (n : ℕ) : Continuous (G n) := by
    obtain ⟨C, hC₀, hC⟩ := hbound (n+1)
    have hL : LipschitzWith (Real.toNNReal C) (G n) := by
      apply LipschitzWith.of_dist_le_mul
      intro b a
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal C hC₀]
      exact abs_integral_curve_sub_le (hmeas (n+1)) (hder n) (hcont (n+1))
        (hi n a) (hi n b) (fun x _ => hi (n+1) x) (fun x _ => hC x)
    exact hL.continuous
  have hG (n : ℕ) (x : ℝ) : HasDerivAt (G n) (G (n+1) x) x := by
    have hcont' := hGcont (n+1)
    have hprim := intervalIntegral.integral_hasDerivAt_right
      (a := x) (b := x) (hcont'.intervalIntegrable x x)
      (hcont'.aestronglyMeasurable.stronglyMeasurableAtFilter) hcont'.continuousAt
    have he : (fun y => G n x + ∫ t in x..y, G (n+1) t) = G n := by
      funext y
      rw [← hdiff n x y, add_sub_cancel]
    rw [← he]
    exact hprim.const_add _
  have heq (n : ℕ) : iteratedDeriv n (G 0) = G n := by
    induction n with
    | zero => rw [iteratedDeriv_zero]
    | succ n ih =>
      rw [iteratedDeriv_succ, ih]
      exact funext fun x => (hG n x).deriv
  apply contDiff_of_differentiable_iteratedDeriv
  intro n _
  rw [heq n]
  exact fun x => (hG n x).differentiableAt

private noncomputable def ambientCutoffDerivative (j k : ℕ) (t x : ℝ) (e : FeatureIndex) : ℝ :=
  iteratedDeriv j (gaussianFeature e.1.1) (t - e.1.2) *
    iteratedDeriv k (gaussianFeature e.2.1) (x - e.2.2)

private theorem continuous_ambientCutoffDerivative (j k : ℕ) :
    Continuous (fun q : (ℝ × ℝ) × FeatureIndex => ambientCutoffDerivative j k q.1.1 q.1.2 q.2) := by
  have ht : Continuous (fun q : (ℝ × ℝ) × FeatureIndex =>
      (q.2.1.1, q.1.1 - q.2.1.2)) := by fun_prop
  have hx : Continuous (fun q : (ℝ × ℝ) × FeatureIndex =>
      (q.2.2.1, q.1.2 - q.2.2.2)) := by fun_prop
  exact ((continuous_iteratedDeriv_gaussianFeature j).comp ht).mul
    ((continuous_iteratedDeriv_gaussianFeature k).comp hx)

private theorem hasDerivAt_iteratedGaussianFeature (n : ℕ) (a : Ioi (0 : ℝ)) (y x : ℝ) :
    HasDerivAt (fun z => iteratedDeriv n (gaussianFeature a) (z - y))
      (iteratedDeriv (n + 1) (gaussianFeature a) (x - y)) x := by
  have h : ContDiff ℝ ∞ (gaussianFeature a) := by
    unfold gaussianFeature
    fun_prop
  have hd := ((contDiff_iff_iteratedDeriv.1 h).2 n (ENat.natCast_lt_top n) (x-y)).hasDerivAt
  have hs : HasDerivAt (fun z : ℝ => z - y) (1 : ℝ) x :=
    (hasDerivAt_id x).sub_const y
  rw [iteratedDeriv_succ]
  simpa only [Function.comp_def, mul_one] using hd.comp x hs

private theorem cutoffDerivative_mul_integrable_bound {α β : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hβ : β ∈ Ioo (0 : ℝ) 1) (hNorms : CutoffFeatureDerivativeNorms)
    {N : ℕ} (hN : 2 ≤ N) (f : CutoffFeatureSpace α β N) (j k : ℕ) (t : UnitTime) (x : ℝ) :
    Integrable (fun e => ambientCutoffDerivative j k t.val x e * f e) (cutoffFeatureMeasure α β N) ∧
      (∫ e, ‖ambientCutoffDerivative j k t.val x e * f e‖ ∂cutoffFeatureMeasure α β N) ≤
        Real.sqrt (cutoffFeatureDerivativeNormSq α β N j k) * ‖f‖ := by
  let μ := cutoffFeatureMeasure α β N
  let K := ambientCutoffDerivative j k t.val x
  obtain ⟨hD, hnorm⟩ := hNorms α β hα hβ N hN j k t x
  have hK : MemLp K 2 μ := hD
  let g := hK.toLp K
  have hf : MemLp (f : FeatureIndex → ℝ) 2 μ := Lp.memLp f
  let _ : ENNReal.HolderTriple 2 2 1 := inferInstance
  refine ⟨hK.integrable_mul hf, ?_⟩
  have hg : ‖g‖ = Real.sqrt (cutoffFeatureDerivativeNormSq α β N j k) := by
    have he : ‖g‖ ^ 2 = cutoffFeatureDerivativeNormSq α β N j k := hnorm
    rw [← he, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
  have hK' : MemLp K (ENNReal.ofReal 2) μ := by simpa only [ENNReal.ofReal_ofNat] using hK
  have hf' : MemLp (f : FeatureIndex → ℝ) (ENNReal.ofReal 2) μ := by simpa only [ENNReal.ofReal_ofNat] using hf
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hK' hf'
  change (∫ e, ‖K e * f e‖ ∂μ) ≤ _
  rw [← hg, show ‖g‖ = lpNorm K 2 μ from Lp.norm_toLp _ _, Lp.norm_def,
    toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hK.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable]
  simpa only [norm_mul, ENNReal.toReal_ofNat, one_div] using h

private theorem cutoffFeaturePotential_eq_ambient {α β : ℝ} {N : ℕ}
    (f : CutoffFeatureSpace α β N) (t : UnitTime) (x : ℝ) :
    cutoffFeaturePotential α β N f t x =
      ∫ e, ambientCutoffDerivative 0 0 t.val x e * f e ∂cutoffFeatureMeasure α β N := by
  simp only [cutoffFeaturePotential, ambientCutoffDerivative, featureKernel, iteratedDeriv_zero]

private theorem continuous_temporalGaussian_fixed_time (j : ℕ) (t : ℝ) :
    Continuous (fun e : FeatureIndex => iteratedDeriv j (gaussianFeature e.1.1) (t - e.1.2)) := by
  have hp : Continuous (fun e : FeatureIndex => (e.1.1, t - e.1.2)) :=
    (continuous_fst.comp continuous_fst).prodMk (continuous_const.sub (continuous_snd.comp continuous_fst))
  exact (continuous_iteratedDeriv_gaussianFeature j).comp hp

private theorem continuous_spatialGaussian_fixed_space (k : ℕ) (x : ℝ) :
    Continuous (fun e : FeatureIndex => iteratedDeriv k (gaussianFeature e.2.1) (x - e.2.2)) := by
  have hp : Continuous (fun e : FeatureIndex => (e.2.1, x - e.2.2)) :=
    (continuous_fst.comp continuous_snd).prodMk (continuous_const.sub (continuous_snd.comp continuous_snd))
  exact (continuous_iteratedDeriv_gaussianFeature k).comp hp

private theorem continuous_temporalGaussian_variable_time (j : ℕ) :
    Continuous (fun q : ℝ × FeatureIndex => iteratedDeriv j (gaussianFeature q.2.1.1) (q.1 - q.2.1.2)) := by
  have hp : Continuous (fun q : ℝ × FeatureIndex => (q.2.1.1, q.1 - q.2.1.2)) :=
    (continuous_fst.comp (continuous_fst.comp continuous_snd)).prodMk
      (continuous_fst.sub (continuous_snd.comp (continuous_fst.comp continuous_snd)))
  exact (continuous_iteratedDeriv_gaussianFeature j).comp hp

private theorem continuous_spatialGaussian_variable_space (k : ℕ) :
    Continuous (fun q : ℝ × FeatureIndex => iteratedDeriv k (gaussianFeature q.2.2.1) (q.1 - q.2.2.2)) := by
  have hp : Continuous (fun q : ℝ × FeatureIndex => (q.2.2.1, q.1 - q.2.2.2)) :=
    (continuous_fst.comp (continuous_snd.comp continuous_snd)).prodMk
      (continuous_fst.sub (continuous_snd.comp (continuous_snd.comp continuous_snd)))
  exact (continuous_iteratedDeriv_gaussianFeature k).comp hp

private theorem continuous_ambientCutoffDerivative_space (k : ℕ) (t : ℝ) :
    Continuous (fun q : ℝ × FeatureIndex => ambientCutoffDerivative 0 k t q.1 q.2) := by
  unfold ambientCutoffDerivative
  exact ((continuous_temporalGaussian_fixed_time 0 t).comp continuous_snd).mul
    (continuous_spatialGaussian_variable_space k)

private theorem continuous_ambientCutoffDerivative_time (j : ℕ) (x : ℝ) :
    Continuous (fun q : ℝ × FeatureIndex => ambientCutoffDerivative j 0 q.1 x q.2) := by
  unfold ambientCutoffDerivative
  exact (continuous_temporalGaussian_variable_time j).mul
    ((continuous_spatialGaussian_fixed_space 0 x).comp continuous_snd)

private theorem contDiff_cutoffFeaturePotential_space {α β : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hβ : β ∈ Ioo (0 : ℝ) 1) (hNorms : CutoffFeatureDerivativeNorms)
    {N : ℕ} (hN : 2 ≤ N) (f : CutoffFeatureSpace α β N) (t : UnitTime) :
    ContDiff ℝ ∞ (cutoffFeaturePotential α β N f t) := by
  have := featureMeasure_sigmaFinite α β
  have : SFinite (cutoffFeatureMeasure α β N) := by unfold cutoffFeatureMeasure; infer_instance
  let F (k : ℕ) (x : ℝ) (e : FeatureIndex) := ambientCutoffDerivative 0 k t.val x e * f e
  have hcont := fun k : ℕ => continuous_ambientCutoffDerivative_space k t.val
  have hm (k : ℕ) : Measurable (Function.uncurry (F k)) :=
    (hcont k).measurable.mul ((Lp.stronglyMeasurable f).measurable.comp measurable_snd)
  have hd (k : ℕ) (x : ℝ) (e : FeatureIndex) :
      HasDerivAt (fun y => F k y e) (F (k+1) x e) x :=
    ((hasDerivAt_iteratedGaussianFeature k e.2.1 e.2.2 x).const_mul
      (iteratedDeriv 0 (gaussianFeature e.1.1) (t.val - e.1.2))).mul_const (f e)
  have hc (k : ℕ) (e : FeatureIndex) : Continuous (fun x => F k x e) :=
    ((hcont k).comp (continuous_id.prodMk continuous_const)).mul continuous_const
  have hL (k : ℕ) (x : ℝ) := cutoffDerivative_mul_integrable_bound hα hβ hNorms hN f 0 k t x
  have h := smooth_parameter_integral_of_norm_bounds (μ := cutoffFeatureMeasure α β N)
    F hm hd hc (fun k x => (hL k x).1) (fun k => ⟨_, by positivity, fun x => (hL k x).2⟩)
  have he : (fun x => ∫ e, F 0 x e ∂cutoffFeatureMeasure α β N) =
      cutoffFeaturePotential α β N f t :=
    funext fun x => (cutoffFeaturePotential_eq_ambient f t x).symm
  rwa [he] at h

private theorem measurable_cutoffFeaturePotential {α β : ℝ} {N : ℕ}
    (f : CutoffFeatureSpace α β N) :
    Measurable (fun q : UnitTime × ℝ => cutoffFeaturePotential α β N f q.1 q.2) := by
  have := featureMeasure_sigmaFinite α β
  have : SFinite (cutoffFeatureMeasure α β N) := by unfold cutoffFeatureMeasure; infer_instance
  let F (q : (UnitTime × ℝ) × FeatureIndex) :=
    observationFeature (q.1.1.val, q.1.2) q.2 * f q.2
  have hp : Measurable (fun q : (UnitTime × ℝ) × FeatureIndex => ((q.1.1.val, q.1.2), q.2)) :=
    ((measurable_subtype_coe.comp measurable_fst.fst).prodMk measurable_fst.snd).prodMk measurable_snd
  have hf : Measurable (fun q : (UnitTime × ℝ) × FeatureIndex => f q.2) :=
    (Lp.stronglyMeasurable f).measurable.comp measurable_snd
  have hF : Measurable F := (measurable_observationFeature.comp hp).mul hf
  have he (q : UnitTime × ℝ) :
      cutoffFeaturePotential α β N f q.1 q.2 = ∫ e, F (q,e) ∂cutoffFeatureMeasure α β N := by
    simp only [F, cutoffFeaturePotential,
      observationFeature_of_nonneg (q.1.val, q.2) q.1.property.1]
  simp_rw [he]
  exact (hF.stronglyMeasurable.integral_prod_right' (ν := cutoffFeatureMeasure α β N)).measurable

private theorem cutoffFeaturePotential_time_bound {α β : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hβ : β ∈ Ioo (0 : ℝ) 1) (hNorms : CutoffFeatureDerivativeNorms)
    {N : ℕ} (hN : 2 ≤ N) (f : CutoffFeatureSpace α β N) (t s : UnitTime) (x : ℝ) :
    |cutoffFeaturePotential α β N f t x - cutoffFeaturePotential α β N f s x| ≤
      (Real.sqrt (cutoffFeatureDerivativeNormSq α β N 1 0) * ‖f‖) * |(t : ℝ) - s| := by
  have := featureMeasure_sigmaFinite α β
  have : SFinite (cutoffFeatureMeasure α β N) := by unfold cutoffFeatureMeasure; infer_instance
  let F (j : ℕ) (u : ℝ) (e : FeatureIndex) := ambientCutoffDerivative j 0 u x e * f e
  have hcont := continuous_ambientCutoffDerivative_time 1 x
  have hm : Measurable (Function.uncurry (F 1)) :=
    hcont.measurable.mul ((Lp.stronglyMeasurable f).measurable.comp measurable_snd)
  have hd (u : ℝ) (e : FeatureIndex) : HasDerivAt (fun v => F 0 v e) (F 1 u e) u :=
    ((hasDerivAt_iteratedGaussianFeature 0 e.1.1 e.1.2 u).mul_const
      (iteratedDeriv 0 (gaussianFeature e.2.1) (x - e.2.2))).mul_const (f e)
  have hc (e : FeatureIndex) : Continuous (fun u => F 1 u e) :=
    (hcont.comp (continuous_id.prodMk continuous_const)).mul continuous_const
  have hsub : uIcc (s : ℝ) (t : ℝ) ⊆ Icc 0 1 :=
    (convex_Icc (0 : ℝ) 1).ordConnected.uIcc_subset s.property t.property
  have hL (u : ℝ) (hu : u ∈ uIcc (s : ℝ) (t : ℝ)) :=
    cutoffDerivative_mul_integrable_bound hα hβ hNorms hN f 1 0 ⟨u, hsub hu⟩ x
  have ha := (cutoffDerivative_mul_integrable_bound hα hβ hNorms hN f 0 0 s x).1
  have hb := (cutoffDerivative_mul_integrable_bound hα hβ hNorms hN f 0 0 t x).1
  simp_rw [cutoffFeaturePotential_eq_ambient f]
  exact abs_integral_curve_sub_le hm hd hc ha hb (fun u hu => (hL u hu).1)
    (fun u hu => (hL u hu).2)

/-- Lemma 5.12 for the actual cutoff L² controls. The derivative norm premise
gives smooth spatial sections and a uniform time modulus. -/
theorem cutoffFeaturePotential_hypA {α β : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hβ : β ∈ Ioo (0 : ℝ) 1) (hNorms : CutoffFeatureDerivativeNorms)
    {N : ℕ} (hN : 2 ≤ N) (f : PositiveCutoffControl α β N) :
    PotentialHypA (cutoffFeaturePotential α β N f.val) := by
  refine ⟨measurable_cutoffFeaturePotential f.val, cutoffFeaturePotential_nonneg f, ?_,
    contDiff_cutoffFeaturePotential_space hα hβ hNorms hN f.val, ?_⟩
  · let B := Real.sqrt (cutoffFeatureDerivativeNormSq α β N 0 0) * ‖f.val‖
    exact ⟨max B 1, zero_lt_one.trans_le (le_max_right B 1), fun t x =>
      (le_abs_self _).trans ((cutoffFeaturePotential_abs_le hα hβ hNorms hN f.val t x).trans
        (le_max_left B 1))⟩
  · let C := Real.sqrt (cutoffFeatureDerivativeNormSq α β N 1 0) * ‖f.val‖
    have hC : 0 ≤ C := by dsimp [C]; positivity
    refine ⟨fun u => C * u, fun _ _ _ _ h => mul_le_mul_of_nonneg_left h hC,
      fun u hu => mul_nonneg hC hu.1, mul_zero _, ?_,
      cutoffFeaturePotential_time_bound hα hβ hNorms hN f.val⟩
    have h : Continuous (fun u : ℝ => C * u) := continuous_const.mul continuous_id
    have ht : Tendsto (fun u : ℝ => C * u) (𝓝[>] (0 : ℝ)) (𝓝 (C * 0)) :=
      h.continuousAt.continuousWithinAt
    simpa only [mul_zero] using ht

end SWEColored
