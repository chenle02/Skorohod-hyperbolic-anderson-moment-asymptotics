module

public import SWEExactMomentsR6.FeatureTensor
public import SWEExactMomentsR6.OrderedWaveMass
public import SWEExactMomentsR6.ColoredCovariance
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Tactic

@[expose] public section
set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SWEColored

open SWER5 SWER6Amplitude

/-- The observation feature on ambient space-time. The chain measure only
uses its restriction to nonnegative times. -/
noncomputable def observationFeature (ξ : ℝ × ℝ) (e : FeatureIndex) : ℝ :=
  featureKernel (⟨max ξ.1 0, le_max_right _ _⟩, ξ.2) e

theorem observationFeature_of_nonneg (ξ : ℝ × ℝ) (ht : 0 ≤ ξ.1) (e : FeatureIndex) :
    observationFeature ξ e = featureKernel (⟨ξ.1, ht⟩, ξ.2) e := by
  simp [observationFeature, max_eq_left ht]

private theorem continuous_observationFeature :
    Continuous (fun q : (ℝ × ℝ) × FeatureIndex => observationFeature q.1 q.2) := by
  unfold observationFeature featureKernel gaussianFeature
  have ha : Continuous (fun q : (ℝ × ℝ) × FeatureIndex => (q.2.1.1 : ℝ)) :=
    continuous_subtype_val.comp (continuous_fst.comp (continuous_fst.comp continuous_snd))
  have hb : Continuous (fun q : (ℝ × ℝ) × FeatureIndex => (q.2.2.1 : ℝ)) :=
    continuous_subtype_val.comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
  change Continuous (fun q : (ℝ × ℝ) × FeatureIndex =>
    ((4 * (q.2.1.1 : ℝ) / Real.pi) ^ (1 / 4 : ℝ) *
      Real.exp (-2 * (q.2.1.1 : ℝ) * (max q.1.1 0 - q.2.1.2) ^ 2)) *
    ((4 * (q.2.2.1 : ℝ) / Real.pi) ^ (1 / 4 : ℝ) *
      Real.exp (-2 * (q.2.2.1 : ℝ) * (q.1.2 - q.2.2.2) ^ 2)))
  fun_prop (disch := norm_num)

/-- The observation feature is jointly measurable in observation and feature coordinates. -/
theorem measurable_observationFeature :
    Measurable (fun q : (ℝ × ℝ) × FeatureIndex => observationFeature q.1 q.2) :=
  continuous_observationFeature.measurable

private theorem observationFeature_nonneg (ξ : ℝ × ℝ) (e : FeatureIndex) :
    0 ≤ observationFeature ξ e := by
  have ha := e.1.1.property
  have hb := e.2.1.property
  change 0 < (e.1.1 : ℝ) at ha
  change 0 < (e.2.1 : ℝ) at hb
  unfold observationFeature featureKernel gaussianFeature
  positivity

/-- The integral formula for Lemma 4.1's degree-one feature map. -/
noncomputable def featureTransform (φ : ℝ × ℝ → ℝ) (e : FeatureIndex) : ℝ :=
  ∫ ξ, φ ξ * observationFeature ξ e
    ∂(((volume : Measure ℝ).restrict (Ici 0)).prod volume)

/-- The coordinatewise feature integral, on the nonnegative-time chain measure. -/
noncomputable def featureTensorTransform {n : ℕ} (f : (Fin n → ℝ × ℝ) → ℝ)
    (e : Fin n → FeatureIndex) : ℝ :=
  ∫ ξ, f ξ * (∏ j : Fin n, observationFeature (ξ j) (e j))
    ∂orderedChainMeasure (Ici 0) n

/-- On elementary tensors the coordinatewise feature integral applies the
degree-one map from Lemma 4.1 in each coordinate. -/
theorem featureTensorTransform_prod {n : ℕ} (φ : Fin n → ℝ × ℝ → ℝ)
    (e : Fin n → FeatureIndex) :
    featureTensorTransform (fun ξ => ∏ j : Fin n, φ j (ξ j)) e =
      ∏ j : Fin n, featureTransform (φ j) (e j) := by
  unfold featureTensorTransform featureTransform orderedChainMeasure
  simp_rw [← Finset.prod_mul_distrib]
  exact integral_fin_nat_prod_eq_prod
    (μ := fun _ : Fin n => ((volume : Measure ℝ).restrict (Ici 0)).prod volume)
    (fun j ξ => φ j ξ * observationFeature ξ (e j))

set_option maxHeartbeats 700000 in
private theorem measurable_featureTensorIntegrand {n : ℕ}
    {f : (Fin n → ℝ × ℝ) → ℝ} (hf : Measurable f) :
    Measurable (fun q : (Fin n → ℝ × ℝ) × (Fin n → FeatureIndex) =>
      f q.1 * ∏ j : Fin n, observationFeature (q.1 j) (q.2 j)) := by
  have hleft (j : Fin n) : Measurable
      (fun q : (Fin n → ℝ × ℝ) × (Fin n → FeatureIndex) => q.1 j) :=
    (measurable_pi_apply j).comp measurable_fst
  have hright (j : Fin n) : Measurable
      (fun q : (Fin n → ℝ × ℝ) × (Fin n → FeatureIndex) => q.2 j) :=
    (measurable_pi_apply j).comp measurable_snd
  have hfactor (j : Fin n) : Measurable
      (fun q : (Fin n → ℝ × ℝ) × (Fin n → FeatureIndex) =>
        observationFeature (q.1 j) (q.2 j)) :=
    continuous_observationFeature.measurable.comp ((hleft j).prodMk (hright j))
  exact (hf.comp measurable_fst).mul (Finset.measurable_prod _ fun j _ => hfactor j)

theorem measurable_featureTensorTransform {n : ℕ} {f : (Fin n → ℝ × ℝ) → ℝ}
    (hf : Measurable f) : Measurable (featureTensorTransform f) := by
  have : SFinite (orderedChainMeasure (Ici 0) n) := by
    unfold orderedChainMeasure
    infer_instance
  exact ((measurable_featureTensorIntegrand hf).stronglyMeasurable.integral_prod_left'
    (μ := orderedChainMeasure (Ici 0) n)).measurable

private noncomputable def observationFeatureBound (e : FeatureIndex) : ℝ :=
  (4 * (e.1.1 : ℝ) / Real.pi) ^ (1 / 4 : ℝ) *
    (4 * (e.2.1 : ℝ) / Real.pi) ^ (1 / 4 : ℝ)

private theorem observationFeature_le_bound (ξ : ℝ × ℝ) (e : FeatureIndex) :
    observationFeature ξ e ≤ observationFeatureBound e := by
  have ha : 0 < (e.1.1 : ℝ) := e.1.1.property
  have hb : 0 < (e.2.1 : ℝ) := e.2.1.property
  have hg (a v : ℝ) (h : 0 < a) :
      gaussianFeature a v ≤ (4 * a / Real.pi) ^ (1 / 4 : ℝ) := by
    unfold gaussianFeature
    apply mul_le_of_le_one_right (by positivity)
    rw [Real.exp_le_one_iff, show -2 * a * v ^ 2 = -(2 * a * v ^ 2) by ring]
    exact neg_nonpos.mpr (by positivity)
  unfold observationFeature featureKernel observationFeatureBound
  apply mul_le_mul (hg _ _ ha) (hg _ _ hb)
  · unfold gaussianFeature
    positivity
  · positivity

/-- The feature image of the ordered wave kernel for the endpoint (1,0). -/
noncomputable def orderedFeatureKernel (n : ℕ) (R : ℝ) (e : Fin n → FeatureIndex) : ℝ :=
  featureTensorTransform (fun ξ => orderedWaveKernel R ξ (1, 0)) e

private theorem norm_orderedFeatureIntegrand_le (n : ℕ) {R : ℝ} (hR : 0 < R)
    (ξ : Fin n → ℝ × ℝ) (e : Fin n → FeatureIndex) :
    ‖orderedWaveKernel R ξ (1, 0) * ∏ j : Fin n, observationFeature (ξ j) (e j)‖ ≤
      orderedWaveKernel R ξ (1, 0) * ∏ j : Fin n, observationFeatureBound (e j) := by
  have hw : 0 ≤ orderedWaveKernel R ξ (1, 0) := orderedWaveKernel_nonneg hR ξ _
  have hf (j : Fin n) : 0 ≤ observationFeature (ξ j) (e j) := observationFeature_nonneg _ _
  rw [Real.norm_of_nonneg (mul_nonneg hw (Finset.prod_nonneg fun j _ => hf j))]
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun j _ => hf j)
    (fun j _ => observationFeature_le_bound (ξ j) (e j))) hw

/-- For fixed feature coordinates, the ordered feature integral is a genuine
Bochner integral. Every Gaussian factor is bounded by its normalization. -/
theorem orderedFeatureKernel_integrable (n : ℕ) {R : ℝ} (hR : 0 < R)
    (e : Fin n → FeatureIndex) :
    Integrable (fun ξ => orderedWaveKernel R ξ (1, 0) *
      ∏ j : Fin n, observationFeature (ξ j) (e j)) (orderedChainMeasure (Ici 0) n) := by
  have hf : Measurable (fun ξ : Fin n → ℝ × ℝ => orderedWaveKernel R ξ (1, 0)) :=
    (measurable_orderedWaveKernel n R).comp (measurable_id.prodMk measurable_const)
  have hi := orderedWaveKernel_integrable (S := Ici 0) hR n (1, 0)
    zero_le_one (fun _ h => h.1.le)
  have hm : AEStronglyMeasurable (fun ξ => orderedWaveKernel R ξ (1, 0) *
      ∏ j : Fin n, observationFeature (ξ j) (e j)) (orderedChainMeasure (Ici 0) n) :=
    ((measurable_featureTensorIntegrand hf).comp
      (measurable_id.prodMk (measurable_const (a := e)))).aestronglyMeasurable
  exact (hi.mul_const (∏ j : Fin n, observationFeatureBound (e j))).mono'
    hm (Filter.Eventually.of_forall fun ξ => norm_orderedFeatureIntegrand_le n hR ξ e)

private theorem gaussianFeature_nonneg (a v : ℝ) (ha : 0 < a) :
    0 ≤ gaussianFeature a v := by
  unfold gaussianFeature
  positivity

private theorem gaussianFeature_even (a v : ℝ) :
    gaussianFeature a (-v) = gaussianFeature a v := by
  simp [gaussianFeature]

private theorem lintegral_gaussianFeature_overlap (a u v : ℝ) (ha : 0 < a) :
    (∫⁻ y : ℝ, ENNReal.ofReal (gaussianFeature a (u - y) * gaussianFeature a (v - y))) =
      ENNReal.ofReal (Real.exp (-((u - v) ^ 2 * a))) := by
  let g (w : ℝ) := gaussianFeature a w * gaussianFeature a ((u - v) - w)
  have he (y : ℝ) : gaussianFeature a (u - y) * gaussianFeature a (v - y) = g (u - y) := by
    have hs : v - y = -((u - v) - (u - y)) := by ring
    rw [hs, gaussianFeature_even]
  have hg : Integrable g := by
    have hi : Integrable (gaussianFeature a) := by
      unfold gaussianFeature
      simpa only [neg_mul] using
        (integrable_exp_neg_mul_sq (b := 2 * a) (by positivity)).const_mul
          ((4 * a / Real.pi) ^ (1 / 4 : ℝ))
    have hgm : Measurable g := by
      unfold g gaussianFeature
      fun_prop
    apply (hi.mul_const ((4 * a / Real.pi) ^ (1 / 4 : ℝ))).mono' hgm.aestronglyMeasurable
    refine Filter.Eventually.of_forall fun w => ?_
    rw [Real.norm_of_nonneg (mul_nonneg (gaussianFeature_nonneg _ _ ha)
      (gaussianFeature_nonneg _ _ ha))]
    apply mul_le_mul_of_nonneg_left _ (gaussianFeature_nonneg _ _ ha)
    unfold gaussianFeature
    apply mul_le_of_le_one_right (by positivity)
    rw [Real.exp_le_one_iff]
    nlinarith [sq_nonneg (u - v - w)]
  have hm : Integrable (fun y : ℝ => g (u - y)) :=
    (integrable_comp_sub_left g u).2 hg
  simp_rw [he]
  rw [← ofReal_integral_eq_lintegral_ofReal hm
    (Filter.Eventually.of_forall fun y => mul_nonneg
      (gaussianFeature_nonneg _ _ ha) (gaussianFeature_nonneg _ _ ha)),
    integral_sub_left_eq_self, gaussianFeature_convolution ha]
  rw [neg_mul, mul_comm a ((u - v) ^ 2)]

private theorem measurable_scaleWeight (ρ : ℝ) : Measurable (scaleWeight ρ) :=
  (continuous_subtype_val.rpow_const (fun a => Or.inl a.property.ne')).measurable.div_const _

private theorem scaleWeight_nonneg {ρ : ℝ} (hρ : 0 < ρ) (a : Ioi (0 : ℝ)) :
    0 ≤ scaleWeight ρ a :=
  div_nonneg (Real.rpow_nonneg a.property.le _) (Real.Gamma_pos_of_pos (by linarith)).le

private theorem lintegral_weighted_gaussianFeature_overlap {ρ : ℝ} (hρ : 0 < ρ) (u v : ℝ) :
    (∫⁻ q : Ioi (0 : ℝ) × ℝ,
      ENNReal.ofReal (scaleWeight ρ q.1 * (gaussianFeature q.1 (u - q.2) *
        gaussianFeature q.1 (v - q.2))) ∂
      (((volume : Measure ℝ).comap Subtype.val).prod volume)) =
      covarianceScaleIntegral (Ioi 0) ρ (u - v) := by
  have hg (w : ℝ) :
      Measurable (fun q : Ioi (0 : ℝ) × ℝ => gaussianFeature (q.1 : ℝ) (w - q.2)) := by
    unfold gaussianFeature
    have hc : Continuous (fun q : Ioi (0 : ℝ) × ℝ => (q.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    fun_prop (disch := norm_num)
  have hm : Measurable (fun q : Ioi (0 : ℝ) × ℝ =>
      ENNReal.ofReal (scaleWeight ρ q.1 * (gaussianFeature q.1 (u - q.2) *
        gaussianFeature q.1 (v - q.2)))) :=
    (((measurable_scaleWeight ρ).comp measurable_fst).mul
      ((hg u).mul (hg v))).ennreal_ofReal
  rw [lintegral_prod _ hm.aemeasurable]
  trans ∫⁻ a : Ioi (0 : ℝ), ENNReal.ofReal (covarianceScaleDensity ρ (u - v) a)
    ∂(volume : Measure ℝ).comap Subtype.val
  · apply lintegral_congr
    intro a
    simp_rw [ENNReal.ofReal_mul (scaleWeight_nonneg hρ a)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_gaussianFeature_overlap
      _ _ _ a.property, ← ENNReal.ofReal_mul (scaleWeight_nonneg hρ a)]
    congr 1
    simp only [scaleWeight, covarianceScaleDensity, div_mul_eq_mul_div]
  · exact lintegral_subtype_comap (μ := (volume : Measure ℝ))
      (s := Ioi (0 : ℝ)) measurableSet_Ioi
      (fun a : ℝ => ENNReal.ofReal (covarianceScaleDensity ρ (u - v) a))

/-- The one-coordinate Gaussian mixture of the overlap gives the Riesz
scale integral. The Riesz weight is carried by the feature measure. -/
theorem lintegral_gaussian_overlap_withDensity {ρ : ℝ} (hρ : 0 < ρ) (u v : ℝ) :
    (∫⁻ q : Ioi (0 : ℝ) × ℝ, ENNReal.ofReal (gaussianFeature q.1 (u-q.2)) *
      ENNReal.ofReal (gaussianFeature q.1 (v-q.2)) ∂
      (((volume : Measure ℝ).comap Subtype.val).prod volume).withDensity
        (fun q => ENNReal.ofReal (scaleWeight ρ q.1))) =
      covarianceScaleIntegral (Ioi 0) ρ (u-v) := by
  have hf (x : ℝ) : Measurable (fun q : Ioi (0 : ℝ) × ℝ =>
      ENNReal.ofReal (gaussianFeature q.1 (x-q.2))) := by
    unfold gaussianFeature
    have hc : Continuous (fun q : Ioi (0 : ℝ) × ℝ => (q.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    exact (show Continuous (fun q : Ioi (0 : ℝ) × ℝ =>
      (4 * (q.1 : ℝ) / Real.pi) ^ (1 / 4 : ℝ) *
      Real.exp (-2 * (q.1 : ℝ) * (x-q.2)^2)) by fun_prop (disch := norm_num)).measurable.ennreal_ofReal
  have hp : Measurable (fun q : Ioi (0 : ℝ) × ℝ =>
      ENNReal.ofReal (gaussianFeature q.1 (u-q.2)) *
        ENNReal.ofReal (gaussianFeature q.1 (v-q.2))) := (hf u).mul (hf v)
  have hw : Measurable (fun q : Ioi (0 : ℝ) × ℝ => ENNReal.ofReal (scaleWeight ρ q.1)) :=
    ((measurable_scaleWeight ρ).comp measurable_fst).ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul _ hw hp]
  rw [← lintegral_weighted_gaussianFeature_overlap hρ u v]
  apply lintegral_congr
  intro q
  rw [ENNReal.ofReal_mul (scaleWeight_nonneg hρ q.1),
    ENNReal.ofReal_mul (gaussianFeature_nonneg _ _ q.1.property)]
  rfl

set_option maxHeartbeats 800000 in
/-- Integrating the product of two observation features gives the full
covariance in its nonnegative Gaussian-mixture form. -/
theorem lintegral_observationFeature_overlap {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (ξ η : ℝ × ℝ) (hξ : 0 ≤ ξ.1) (hη : 0 ≤ η.1) :
    (∫⁻ e, ENNReal.ofReal (observationFeature ξ e * observationFeature η e)
      ∂featureMeasure α β) = coloredCovariance α β (ξ.1 - η.1, ξ.2 - η.2) := by
  let part (ρ u v : ℝ) (q : Ioi (0 : ℝ) × ℝ) :=
    ENNReal.ofReal (scaleWeight ρ q.1 *
      (gaussianFeature q.1 (u - q.2) * gaussianFeature q.1 (v - q.2)))
  let μ : Measure (Ioi (0 : ℝ) × ℝ) := ((volume : Measure ℝ).comap Subtype.val).prod volume
  have hweight : Measurable (fun e : FeatureIndex =>
      ENNReal.ofReal (scaleWeight β e.1.1 * scaleWeight α e.2.1)) :=
    ((((measurable_scaleWeight β).comp measurable_fst).comp measurable_fst).mul
      (((measurable_scaleWeight α).comp measurable_fst).comp measurable_snd)).ennreal_ofReal
  have hfeature (z : ℝ × ℝ) : Measurable (observationFeature z) :=
    continuous_observationFeature.measurable.comp (measurable_const.prodMk measurable_id)
  have hp : Measurable (fun e => ENNReal.ofReal (observationFeature ξ e * observationFeature η e)) :=
    ((hfeature ξ).mul (hfeature η)).ennreal_ofReal
  rw [featureMeasure, lintegral_withDensity_eq_lintegral_mul _ hweight hp]
  have hpart (ρ u v : ℝ) : Measurable (part ρ u v) := by
    have hg (w : ℝ) :
        Measurable (fun q : Ioi (0 : ℝ) × ℝ => gaussianFeature (q.1 : ℝ) (w - q.2)) := by
      unfold gaussianFeature
      have hc : Continuous (fun q : Ioi (0 : ℝ) × ℝ => (q.1 : ℝ)) :=
        continuous_subtype_val.comp continuous_fst
      fun_prop (disch := norm_num)
    exact (((measurable_scaleWeight ρ).comp measurable_fst).mul
      ((hg u).mul (hg v))).ennreal_ofReal
  calc
    _ = ∫⁻ e : FeatureIndex, part β ξ.1 η.1 e.1 * part α ξ.2 η.2 e.2 ∂μ.prod μ := by
      apply lintegral_congr
      intro e
      simp only [Pi.mul_apply, observationFeature_of_nonneg ξ hξ, observationFeature_of_nonneg η hη,
        featureKernel, part]
      have ha : 0 < (e.1.1 : ℝ) := e.1.1.property
      have hb : 0 < (e.2.1 : ℝ) := e.2.1.property
      rw [← ENNReal.ofReal_mul (mul_nonneg (scaleWeight_nonneg hβ e.1.1)
        (scaleWeight_nonneg hα e.2.1)), ← ENNReal.ofReal_mul (mul_nonneg
          (scaleWeight_nonneg hβ e.1.1) (mul_nonneg
            (gaussianFeature_nonneg _ _ ha) (gaussianFeature_nonneg _ _ ha)))]
      congr 1
      ring
    _ = _ := by
      have : LocallyCompactSpace (Ioi (0 : ℝ)) := isOpen_Ioi.locallyCompactSpace
      have : IsFiniteMeasureOnCompacts ((volume : Measure ℝ).comap
          (Subtype.val : Ioi (0 : ℝ) → ℝ)) :=
        IsFiniteMeasureOnCompacts.comap' (volume : Measure ℝ) continuous_subtype_val
          (MeasurableEmbedding.subtype_coe measurableSet_Ioi)
      have : SigmaFinite μ := by
        dsimp [μ]
        infer_instance
      rw [lintegral_prod_mul (hpart β ξ.1 η.1).aemeasurable (hpart α ξ.2 η.2).aemeasurable]
      exact congrArg₂ (· * ·)
        (lintegral_weighted_gaussianFeature_overlap hβ ξ.1 η.1)
        (lintegral_weighted_gaussianFeature_overlap hα ξ.2 η.2)

private theorem lintegral_covarianceScaleIntegral_Icc_lt_top {ρ : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (a b : ℝ) :
    (∫⁻ v in Icc a b, covarianceScaleIntegral (Ioi 0) ρ v) < ∞ := by
  let g (v : ℝ) := (covarianceScaleIntegral (Ioi 0) ρ v).toReal
  have hg : Measurable g := (measurable_covarianceScaleIntegral (Ioi 0) ρ).ennreal_toReal
  have he (v : ℝ) (hv : v ≠ 0) : g v = |v| ^ (-ρ) := by
    change (covarianceScaleIntegral (Ioi 0) ρ v).toReal = _
    rw [covarianceScaleIntegral_eq_riesz hρ hv, ENNReal.toReal_ofReal
      (Real.rpow_nonneg (abs_nonneg v) _)]
  have hi : LocallyIntegrable g (volume : Measure ℝ) := by
    apply locallyIntegrable_of_norm_le_rpow (C := 1) (α := ρ) (by simp)
    · simpa using hρ₁
    · filter_upwards [(volume : Measure ℝ).ae_ne 0] with v hv
      rw [he v hv, one_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg v) _),
        Real.norm_eq_abs]
    · exact hg.aestronglyMeasurable
  have hb := hi.integrableOn_isCompact (k := Icc a b) isCompact_Icc
  have hn : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Icc a b)] g :=
    Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg
  have hae : covarianceScaleIntegral (Ioi 0) ρ =ᵐ[(volume : Measure ℝ).restrict (Icc a b)]
      fun v => ENNReal.ofReal (g v) := ae_restrict_of_ae (((volume : Measure ℝ).ae_ne 0).mono
    fun v hv => (covarianceScaleIntegral_eq_riesz hρ hv).trans
      (congrArg ENNReal.ofReal (he v hv).symm))
  rw [lintegral_congr_ae hae]
  exact (hasFiniteIntegral_iff_ofReal hn).1 hb.hasFiniteIntegral

private theorem lintegral_covarianceScaleIntegral_Icc_pair_lt_top {ρ : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (a b : ℝ) :
    (∫⁻ x in Icc a b, ∫⁻ y in Icc a b, covarianceScaleIntegral (Ioi 0) ρ (x - y)) < ∞ := by
  let g := covarianceScaleIntegral (Ioi 0) ρ
  let s := Icc a b
  let t := Icc (a - b) (b - a)
  have hbound : ∀ᵐ x ∂(volume : Measure ℝ).restrict s,
      (∫⁻ y in s, g (x - y)) ≤ ∫⁻ v in t, g v := by
    filter_upwards [ae_restrict_mem (s := s) measurableSet_Icc] with x hx
    rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc,
      ← lintegral_sub_left_eq_self (t.indicator g) x]
    apply lintegral_mono
    intro y
    change s.indicator (fun y => g (x - y)) y ≤ t.indicator g (x - y)
    by_cases hy : y ∈ s
    · have hxy : x - y ∈ t :=
        ⟨sub_le_sub hx.1 hy.2, sub_le_sub hx.2 hy.1⟩
      simp only [indicator_of_mem hy, indicator_of_mem hxy, le_refl]
    · simp [indicator_of_notMem hy]
  apply lt_of_le_of_lt (lintegral_mono_ae hbound)
  rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  exact ENNReal.mul_lt_top (lintegral_covarianceScaleIntegral_Icc_lt_top hρ hρ₁ _ _)
    (isCompact_Icc.measure_lt_top)

private theorem lintegral_fin_prod {n : ℕ} {A : Type*} [MeasurableSpace A]
    {μ : Measure A} [SigmaFinite μ] (f : Fin n → A → ℝ≥0∞)
    (hf : ∀ j, Measurable (f j)) :
    (∫⁻ z : Fin n → A, ∏ j, f j (z j) ∂Measure.pi (fun _ => μ)) =
      ∏ j, ∫⁻ z, f j z ∂μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => A) 0
    have hp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm
    let g (z : Fin n → A) := ∏ j : Fin n, f j.succ (z j)
    have hg : Measurable g :=
      Finset.measurable_prod _ fun j _ => (hf j.succ).comp (measurable_pi_apply j)
    let H (z : Fin (n + 1) → A) := ∏ j, f j (z j)
    have hH : Measurable H := Finset.measurable_prod _ fun j _ =>
      (hf j).comp (measurable_pi_apply j)
    calc
      _ = ∫⁻ z : A × (Fin n → A), H (e.symm z) ∂μ.prod (Measure.pi fun _ => μ) :=
        (hp.lintegral_comp hH).symm
      _ = ∫⁻ z : A × (Fin n → A), f 0 z.1 * g z.2 ∂μ.prod (Measure.pi fun _ => μ) := by
        apply lintegral_congr
        intro z
        simp [e, g, H, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
          Fin.prod_univ_succ]
      _ = _ := by
        rw [lintegral_prod_mul (hf 0).aemeasurable hg.aemeasurable,
          ih (fun j => f j.succ) (fun j => hf j.succ), Fin.prod_univ_succ]

/-- Tonelli for a product of separate nonnegative coordinate functions. -/
theorem lintegral_coordinate_prod {n : ℕ} {A : Type*} [MeasurableSpace A]
    {μ : Measure A} [SigmaFinite μ] (f : Fin n → A → ℝ≥0∞)
    (hf : ∀ j, Measurable (f j)) :
    (∫⁻ z : Fin n → A, ∏ j, f j (z j) ∂Measure.pi (fun _ => μ)) =
      ∏ j, ∫⁻ z, f j z ∂μ :=
  lintegral_fin_prod f hf

private theorem lintegral_sq_swap {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} [SFinite μ] [SFinite ν] (F : A × B → ℝ≥0∞)
    (hF : Measurable F) :
    (∫⁻ e, (∫⁻ x, F (x, e) ∂μ) ^ 2 ∂ν) =
      ∫⁻ xy : A × A, ∫⁻ e, F (xy.1, e) * F (xy.2, e) ∂ν ∂μ.prod μ := by
  have hprod : Measurable (fun z : B × (A × A) =>
      F (z.2.1, z.1) * F (z.2.2, z.1)) :=
    (hF.comp (measurable_snd.fst.prodMk measurable_fst)).mul
      (hF.comp (measurable_snd.snd.prodMk measurable_fst))
  calc
    _ = ∫⁻ e, ∫⁻ xy : A × A, F (xy.1, e) * F (xy.2, e) ∂μ.prod μ ∂ν := by
      apply lintegral_congr
      intro e
      have hslice : Measurable (fun x : A => F (x, e)) :=
        hF.comp (measurable_id.prodMk measurable_const)
      rw [pow_two, lintegral_prod_mul hslice.aemeasurable hslice.aemeasurable]
    _ = _ := lintegral_lintegral_swap hprod.aemeasurable

private theorem featureTensorMeasure_sigmaFinite (α β : ℝ) (n : ℕ) :
    SigmaFinite (featureTensorMeasure α β n) := by
  have := featureMeasure_sigmaFinite α β
  unfold featureTensorMeasure
  infer_instance

private theorem ae_orderedChainMeasure_nonneg (n : ℕ) :
    ∀ᵐ ξ ∂orderedChainMeasure (Ici 0) n, ∀ j : Fin n, 0 ≤ (ξ j).1 := by
  rw [ae_all_iff]
  intro j
  let m : Measure (ℝ × ℝ) := ((volume : Measure ℝ).restrict (Ici 0)).prod volume
  have hm : ∀ᵐ z ∂m, 0 ≤ z.1 :=
    (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ).restrict (Ici 0))
      (ν := (volume : Measure ℝ))).ae (ae_restrict_mem measurableSet_Ici)
  exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => m) j).ae hm

/-- The square of the feature integral pairs a nonnegative chain kernel
with itself through the full product covariance. -/
theorem lintegral_featureTensorTransform_sq {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {n : ℕ} {f : (Fin n → ℝ × ℝ) → ℝ} (hf : Measurable f) (hf₀ : ∀ ξ, 0 ≤ f ξ)
    (hi : ∀ e : Fin n → FeatureIndex, Integrable
      (fun ξ => f ξ * ∏ j : Fin n, observationFeature (ξ j) (e j))
        (orderedChainMeasure (Ici 0) n)) :
    (∫⁻ e, ENNReal.ofReal (featureTensorTransform f e ^ 2) ∂featureTensorMeasure α β n) =
      ∫⁻ xy : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ),
        ENNReal.ofReal (f xy.1) * ENNReal.ofReal (f xy.2) *
          (∏ j : Fin n, coloredCovariance α β
            ((xy.1 j).1 - (xy.2 j).1, (xy.1 j).2 - (xy.2 j).2))
          ∂(orderedChainMeasure (Ici 0) n).prod (orderedChainMeasure (Ici 0) n) := by
  let μ := orderedChainMeasure (Ici 0) n
  let ν := featureTensorMeasure α β n
  have : SigmaFinite μ := by
    unfold μ orderedChainMeasure
    infer_instance
  have : SigmaFinite (featureMeasure α β) := featureMeasure_sigmaFinite α β
  have : SigmaFinite ν := featureTensorMeasure_sigmaFinite α β n
  let K (ξ : Fin n → ℝ × ℝ) (e : Fin n → FeatureIndex) :=
    ∏ j : Fin n, observationFeature (ξ j) (e j)
  let F (q : (Fin n → ℝ × ℝ) × (Fin n → FeatureIndex)) :=
    ENNReal.ofReal (f q.1 * K q.1 q.2)
  have hF : Measurable F := (measurable_featureTensorIntegrand hf).ennreal_ofReal
  have hpoint (e : Fin n → FeatureIndex) :
      ENNReal.ofReal (featureTensorTransform f e ^ 2) = (∫⁻ ξ, F (ξ, e) ∂μ) ^ 2 := by
    have hn : ∀ ξ, 0 ≤ f ξ * K ξ e := fun ξ =>
      mul_nonneg (hf₀ ξ) (Finset.prod_nonneg
        fun j _ => observationFeature_nonneg _ _)
    change ENNReal.ofReal ((∫ ξ, f ξ * K ξ e ∂μ) ^ 2) = _
    rw [ENNReal.ofReal_pow (integral_nonneg hn),
      ofReal_integral_eq_lintegral_ofReal (hi e)
        (Filter.Eventually.of_forall hn)]
  rw [show (fun e => ENNReal.ofReal (featureTensorTransform f e ^ 2)) =
    (fun e => (∫⁻ ξ, F (ξ, e) ∂μ) ^ 2) from funext hpoint, lintegral_sq_swap F hF]
  apply lintegral_congr_ae
  have hx := ae_orderedChainMeasure_nonneg n
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae hx,
    (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae hx] with xy hx hy
  let w (j : Fin n) (e : FeatureIndex) := ENNReal.ofReal
    (observationFeature (xy.1 j) e * observationFeature (xy.2 j) e)
  have hw (j : Fin n) : Measurable (w j) := by
    exact ((continuous_observationFeature.measurable.comp (measurable_const.prodMk measurable_id)).mul
      (continuous_observationFeature.measurable.comp (measurable_const.prodMk measurable_id))).ennreal_ofReal
  have he (e : Fin n → FeatureIndex) :
      F (xy.1, e) * F (xy.2, e) =
        (ENNReal.ofReal (f xy.1) * ENNReal.ofReal (f xy.2)) * ∏ j, w j (e j) := by
    simp only [F, ENNReal.ofReal_mul (hf₀ _)]
    rw [mul_mul_mul_comm]
    congr 1
    unfold K
    rw [← ENNReal.ofReal_mul (Finset.prod_nonneg fun j _ => observationFeature_nonneg _ _),
      ← Finset.prod_mul_distrib, ENNReal.ofReal_prod_of_nonneg]
    exact fun j _ => mul_nonneg (observationFeature_nonneg _ _) (observationFeature_nonneg _ _)
  simp_rw [he]
  have hprod : Measurable (fun e : Fin n → FeatureIndex => ∏ j, w j (e j)) :=
    Finset.measurable_prod _ fun j _ => (hw j).comp (measurable_pi_apply j)
  rw [lintegral_const_mul _ hprod, featureTensorMeasure, lintegral_fin_prod w hw]
  congr 1
  exact Finset.prod_congr rfl fun j _ => lintegral_observationFeature_overlap hα hβ
    (xy.1 j) (xy.2 j) (hx j) (hy j)

/-- The squared feature integral is the covariance pairing of two ordered
chains. The equality holds in the extended nonnegative reals. -/
theorem lintegral_orderedFeatureKernel_sq {α β R : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hR : 0 < R) (n : ℕ) :
    (∫⁻ e, ENNReal.ofReal (orderedFeatureKernel n R e ^ 2) ∂featureTensorMeasure α β n) =
      ∫⁻ xy : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ),
        ENNReal.ofReal (orderedWaveKernel R xy.1 (1, 0)) *
          ENNReal.ofReal (orderedWaveKernel R xy.2 (1, 0)) *
          (∏ j : Fin n, coloredCovariance α β
            ((xy.1 j).1 - (xy.2 j).1, (xy.1 j).2 - (xy.2 j).2))
          ∂(orderedChainMeasure (Ici 0) n).prod (orderedChainMeasure (Ici 0) n) :=
  lintegral_featureTensorTransform_sq hα hβ
    ((measurable_orderedWaveKernel n R).comp (measurable_id.prodMk measurable_const))
    (fun ξ => orderedWaveKernel_nonneg hR ξ _) (orderedFeatureKernel_integrable n hR)

private theorem orderedWaveKernel_coordinate_bound {n : ℕ} {R : ℝ}
    (ξ : Fin n → ℝ × ℝ) (z : ℝ × ℝ) (hk : orderedWaveKernel R ξ z ≠ 0)
    (j : Fin n) : 0 < (ξ j).1 ∧ (ξ j).1 < z.1 ∧
      |z.2 - (ξ j).2| < R * (z.1 - (ξ j).1) := by
  induction n generalizing z with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    rw [orderedWaveKernel_succ] at hk
    split at hk
    next hz =>
      have hstep : waveKernel R (z.1 - (ξ (Fin.last n)).1)
          (z.2 - (ξ (Fin.last n)).2) ≠ 0 := right_ne_zero_of_mul hk
      unfold waveKernel at hstep
      split at hstep
      next hs =>
        refine Fin.lastCases ⟨hz.1, hz.2, hs⟩ (fun i => ?_) j
        have hprefix := ih (Fin.init ξ) (ξ (Fin.last n)) (left_ne_zero_of_mul hk) i
        change 0 < (ξ i.castSucc).1 ∧ (ξ i.castSucc).1 < z.1 ∧
          |z.2 - (ξ i.castSucc).2| < R * (z.1 - (ξ i.castSucc).1)
        refine ⟨hprefix.1, hprefix.2.1.trans hz.2, ?_⟩
        calc
          |z.2 - (ξ i.castSucc).2| ≤
              |z.2 - (ξ (Fin.last n)).2| + |(ξ (Fin.last n)).2 - (ξ i.castSucc).2| :=
            abs_sub_le _ _ _
          _ < _ := by
            have h := add_lt_add hs hprefix.2.2
            change _ + |(ξ (Fin.last n)).2 - (ξ i.castSucc).2| <
              _ + R * ((ξ (Fin.last n)).1 - (ξ i.castSucc).1) at h
            linarith
      next => exact False.elim (hstep rfl)
    next => exact False.elim (hk rfl)

/-- The time coordinates of a nonzero unit-endpoint wave chain lie in the unit interval. -/
theorem orderedWaveKernel_endpoint_mem_Icc {n : ℕ} {R : ℝ} (ξ : Fin n → ℝ × ℝ)
    (hξ : orderedWaveKernel R ξ (1, 0) ≠ 0) (j : Fin n) :
    (ξ j).1 ∈ Icc (0 : ℝ) 1 := by
  have h := orderedWaveKernel_coordinate_bound ξ (1, 0) hξ j
  exact ⟨h.1.le, h.2.1.le⟩

private theorem orderedWaveKernel_le_pow {n : ℕ} {R : ℝ} (hR : 0 < R)
    (ξ : Fin n → ℝ × ℝ) (z : ℝ × ℝ) :
    orderedWaveKernel R ξ z ≤ (1 / (2 * R)) ^ n := by
  classical
  dsimp only [orderedWaveKernel]
  split
  · have hc : (∏ _ : Fin n, (1 : ℝ) / (2 * R)) = (1 / (2 * R)) ^ n := by
      simp
    rw [← hc]
    apply Finset.prod_le_prod₀
    · exact fun _ _ => waveKernel_nonneg hR _ _
    · intro i _
      unfold waveKernel
      split
      · exact le_rfl
      · positivity
  · positivity

private noncomputable def observationCovariance (α β : ℝ) (x y : ℝ × ℝ) : ℝ≥0∞ :=
  coloredCovariance α β (x.1 - y.1, x.2 - y.2)

private theorem measurable_observationCovariance (α β : ℝ) :
    Measurable (fun z : (ℝ × ℝ) × (ℝ × ℝ) => observationCovariance α β z.1 z.2) :=
  (measurable_coloredCovariance α β).comp
    ((measurable_fst.fst.sub measurable_snd.fst).prodMk
      (measurable_fst.snd.sub measurable_snd.snd))

private theorem measurable_pairProduct {A : Type*} [MeasurableSpace A]
    (n : ℕ) {F : A × A → ℝ≥0∞} (hF : Measurable F) :
    Measurable (fun z : (Fin n → A) × (Fin n → A) =>
      ∏ j : Fin n, F (z.1 j, z.2 j)) := by
  have h (j : Fin n) : Measurable
      (F ∘ fun z : (Fin n → A) × (Fin n → A) => (z.1 j, z.2 j)) :=
    hF.comp (((measurable_pi_apply j).comp measurable_fst).prodMk
      ((measurable_pi_apply j).comp measurable_snd))
  exact Finset.measurable_prod Finset.univ (fun j _ => h j)

private theorem lintegral_observationCovariance_box_lt_top {α β : ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (hβ : 0 < β) (hβ₁ : β < 1) (a b c d : ℝ) :
    let m := ((volume : Measure ℝ).restrict (Icc a b)).prod (volume.restrict (Icc c d))
    (∫⁻ z : (ℝ × ℝ) × (ℝ × ℝ), observationCovariance α β z.1 z.2 ∂m.prod m) < ∞ := by
  let t := (volume : Measure ℝ).restrict (Icc a b)
  let s := (volume : Measure ℝ).restrict (Icc c d)
  let m := t.prod s
  let k (ρ v : ℝ) := covarianceScaleIntegral (Ioi 0) ρ v
  have hk (ρ u : ℝ) : Measurable (fun v : ℝ => k ρ (u - v)) :=
    (measurable_covarianceScaleIntegral _ _).comp (measurable_const.sub measurable_id)
  have hprod : Measurable (fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
      observationCovariance α β z.1 z.2) := measurable_observationCovariance α β
  change (∫⁻ z : (ℝ × ℝ) × (ℝ × ℝ), observationCovariance α β z.1 z.2 ∂m.prod m) < ∞
  rw [lintegral_prod _ hprod.aemeasurable]
  have he (x : ℝ × ℝ) :
      (∫⁻ y, observationCovariance α β x y ∂m) =
        (∫⁻ u, k β (x.1 - u) ∂t) * (∫⁻ v, k α (x.2 - v) ∂s) :=
    lintegral_prod_mul (hk β x.1).aemeasurable (hk α x.2).aemeasurable
  have hm (ρ : ℝ) (μ : Measure ℝ) [SFinite μ] :
      Measurable (fun x : ℝ => ∫⁻ y, k ρ (x - y) ∂μ) := by
    exact Measurable.lintegral_prod_right' (f := fun z : ℝ × ℝ => k ρ (z.1 - z.2))
      ((measurable_covarianceScaleIntegral _ _).comp (measurable_fst.sub measurable_snd))
  simp_rw [he]
  rw [lintegral_prod_mul (hm β t).aemeasurable (hm α s).aemeasurable]
  exact ENNReal.mul_lt_top (lintegral_covarianceScaleIntegral_Icc_pair_lt_top hβ hβ₁ a b)
    (lintegral_covarianceScaleIntegral_Icc_pair_lt_top hα hα₁ c d)

private theorem lintegral_observationCovariance_chain {α β : ℝ} (n : ℕ)
    (m : Measure (ℝ × ℝ)) [SigmaFinite m] :
    (∫⁻ z : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ),
        ∏ j : Fin n, observationCovariance α β (z.1 j) (z.2 j)
      ∂(Measure.pi fun _ : Fin n => m).prod (Measure.pi fun _ : Fin n => m)) =
      (∫⁻ z : (ℝ × ℝ) × (ℝ × ℝ), observationCovariance α β z.1 z.2 ∂m.prod m) ^ n := by
  let F (z : (ℝ × ℝ) × (ℝ × ℝ)) := observationCovariance α β z.1 z.2
  have hF : Measurable F := measurable_observationCovariance α β
  let G (z : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ)) :=
    ∏ j : Fin n, F (z.1 j, z.2 j)
  have hG : Measurable G := measurable_pairProduct n hF
  have hinner (x : Fin n → ℝ × ℝ) :
      (∫⁻ y : Fin n → ℝ × ℝ, G (x, y) ∂Measure.pi (fun _ => m)) =
        ∏ j : Fin n, ∫⁻ y, F (x j, y) ∂m :=
    lintegral_fin_prod _ fun j => hF.comp (measurable_const.prodMk measurable_id)
  let g (x : ℝ × ℝ) := ∫⁻ y, F (x, y) ∂m
  have hg : Measurable g := hF.lintegral_prod_right'
  calc
    _ = ∫⁻ z, G z ∂(Measure.pi fun _ : Fin n => m).prod (Measure.pi fun _ : Fin n => m) := rfl
    _ = ∫⁻ x : Fin n → ℝ × ℝ, ∏ j : Fin n, g (x j) ∂Measure.pi (fun _ => m) := by
      rw [lintegral_prod _ hG.aemeasurable]
      exact lintegral_congr hinner
    _ = _ := by
      rw [lintegral_fin_prod _ (fun _ => hg), Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        lintegral_prod _ hF.aemeasurable]

/-- The ordered endpoint feature image belongs to the actual product-measure
L² space under the paper's ranges for the two covariance exponents. -/
theorem orderedFeatureKernel_memLp {α β R : ℝ} (hα : 0 < α) (hα₁ : α < 1)
    (hβ : 0 < β) (hβ₁ : β < 1) (hR : 0 < R) (n : ℕ) :
    MemLp (orderedFeatureKernel n R) 2 (featureTensorMeasure α β n) := by
  classical
  have hf : Measurable (fun ξ : Fin n → ℝ × ℝ => orderedWaveKernel R ξ (1, 0)) :=
    (measurable_orderedWaveKernel n R).comp (measurable_id.prodMk measurable_const)
  have hm : Measurable (orderedFeatureKernel n R) := measurable_featureTensorTransform hf
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2
  refine ⟨(hm.pow_const 2).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun e => sq_nonneg
      (orderedFeatureKernel n R e))).2 ?_⟩
  rw [lintegral_orderedFeatureKernel_sq hα hβ hR n]
  let m : Measure (ℝ × ℝ) := ((volume : Measure ℝ).restrict (Ici 0)).prod volume
  let box := Icc (0 : ℝ) 1 ×ˢ Icc (-R) R
  let S : Set (Fin n → ℝ × ℝ) := Set.univ.pi fun _ => box
  let f (ξ : Fin n → ℝ × ℝ) := orderedWaveKernel R ξ (1, 0)
  let G (z : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ)) :=
    ENNReal.ofReal (f z.1) * ENNReal.ofReal (f z.2) *
      ∏ j : Fin n, observationCovariance α β (z.1 j) (z.2 j)
  have hs {ξ : Fin n → ℝ × ℝ} (hξ : f ξ ≠ 0) : ξ ∈ S := by
    apply Set.mem_univ_pi.mpr
    intro j
    have h := orderedWaveKernel_coordinate_bound ξ (1, 0) hξ j
    change 0 < (ξ j).1 ∧ (ξ j).1 < 1 ∧ |0 - (ξ j).2| < R * (1 - (ξ j).1) at h
    have hspace : |(ξ j).2| ≤ R := by
      have hb : R * (1 - (ξ j).1) ≤ R := by nlinarith [mul_nonneg hR.le h.1.le]
      exact (by simpa only [zero_sub, abs_neg] using h.2.2.le : |(ξ j).2| ≤
        R * (1 - (ξ j).1)).trans hb
    exact ⟨⟨h.1.le, h.2.1.le⟩, abs_le.mp hspace⟩
  have hsupp : Function.support G ⊆ S ×ˢ S := by
    intro z hz
    change G z ≠ 0 at hz
    have hn : ENNReal.ofReal (f z.1) * ENNReal.ofReal (f z.2) ≠ 0 :=
      left_ne_zero_of_mul hz
    exact ⟨hs (fun h => left_ne_zero_of_mul hn (by simp [h])),
      hs (fun h => right_ne_zero_of_mul hn (by simp [h]))⟩
  let μ := Measure.pi (fun _ : Fin n => m)
  have : SigmaFinite m := by
    dsimp [m]
    infer_instance
  change (∫⁻ z, G z ∂μ.prod μ) < ∞
  rw [← setLIntegral_eq_of_support_subset hsupp, ← Measure.prod_restrict,
    Measure.restrict_pi_pi]
  have hbox : m.restrict box =
      ((volume : Measure ℝ).restrict (Icc 0 1)).prod (volume.restrict (Icc (-R) R)) := by
    dsimp [m, box]
    rw [← Measure.prod_restrict, Measure.restrict_restrict measurableSet_Icc,
      Set.inter_eq_left.mpr (show Icc (0 : ℝ) 1 ⊆ Ici 0 from fun _ hx => hx.1)]
  let mb := m.restrict box
  have : SigmaFinite mb := by
    dsimp [mb]
    infer_instance
  let P (z : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ)) :=
    ∏ j : Fin n, observationCovariance α β (z.1 j) (z.2 j)
  let C := ENNReal.ofReal ((1 / (2 * R)) ^ n)
  have hbound (ξ : Fin n → ℝ × ℝ) : ENNReal.ofReal (f ξ) ≤ C :=
    ENNReal.ofReal_le_ofReal (orderedWaveKernel_le_pow hR ξ _)
  have hbnd (z : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ)) :
      G z ≤ (C * C) * P z := mul_le_mul' (mul_le_mul' (hbound z.1) (hbound z.2)) le_rfl
  have hP : Measurable P := measurable_pairProduct n (measurable_observationCovariance α β)
  refine lt_of_le_of_lt (lintegral_mono hbnd) ?_
  rw [lintegral_const_mul _ hP]
  apply ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  change (∫⁻ z, P z ∂(Measure.pi fun _ : Fin n => mb).prod (Measure.pi fun _ : Fin n => mb)) < ∞
  unfold P
  rw [lintegral_observationCovariance_chain n mb]
  apply ENNReal.pow_lt_top
  change (∫⁻ z : (ℝ × ℝ) × (ℝ × ℝ), observationCovariance α β z.1 z.2
    ∂(m.restrict box).prod (m.restrict box)) < ∞
  rw [hbox]
  exact lintegral_observationCovariance_box_lt_top hα hα₁ hβ hβ₁ 0 1 (-R) R

/-- The product-measure L² class of the concrete coordinatewise image. -/
noncomputable def orderedFeatureTensor {α β R : ℝ} (hα : 0 < α) (hα₁ : α < 1)
    (hβ : 0 < β) (hβ₁ : β < 1) (hR : 0 < R) (n : ℕ) : FeatureTensor α β n :=
  (orderedFeatureKernel_memLp hα hα₁ hβ hβ₁ hR n).toLp (orderedFeatureKernel n R)

theorem orderedFeatureTensor_coeFn {α β R : ℝ} (hα : 0 < α) (hα₁ : α < 1)
    (hβ : 0 < β) (hβ₁ : β < 1) (hR : 0 < R) (n : ℕ) :
    (orderedFeatureTensor hα hα₁ hβ hβ₁ hR n : (Fin n → FeatureIndex) → ℝ)
      =ᵐ[featureTensorMeasure α β n] orderedFeatureKernel n R :=
  (orderedFeatureKernel_memLp hα hα₁ hβ hβ₁ hR n).coeFn_toLp

/-- The same concrete coordinatewise image is used by the permutation
average in the Wiener integral. -/
theorem symmetrizedOrderedFeatureTensor_coeFn {α β R : ℝ} (hα : 0 < α) (hα₁ : α < 1)
    (hβ : 0 < β) (hβ₁ : β < 1) (hR : 0 < R) (n : ℕ) :
    (↑(symmetrizeFeatureTensor α β (orderedFeatureTensor hα hα₁ hβ hβ₁ hR n)) :
      FeatureTensor α β n) =ᵐ[featureTensorMeasure α β n]
    fun e => (n.factorial : ℝ)⁻¹ *
      ∑ σ : Equiv.Perm (Fin n), orderedFeatureKernel n R (fun j => e (σ j)) := by
  classical
  let Tn := orderedFeatureTensor hα hα₁ hβ hβ₁ hR n
  have hσ : ∀ᵐ e ∂featureTensorMeasure α β n, ∀ σ : Equiv.Perm (Fin n),
      Tn (fun j => e (σ j)) = orderedFeatureKernel n R (fun j => e (σ j)) :=
    ae_all_iff.2 fun σ => (measurePreserving_featurePerm α β σ).quasiMeasurePreserving.ae
      (orderedFeatureTensor_coeFn hα hα₁ hβ hβ₁ hR n)
  filter_upwards [symmetrizeFeatureTensor_apply_ae α β Tn, hσ] with e ht he
  rw [ht]
  simp only [he]

private theorem featureTensorProduct_memLp {α β : ℝ} {n : ℕ}
    (k : Fin n → FeatureSpace α β) :
    MemLp (fun e : Fin n → FeatureIndex => ∏ j : Fin n, k j (e j)) 2
      (featureTensorMeasure α β n) := by
  have := featureMeasure_sigmaFinite α β
  have hm : Measurable (fun e : Fin n → FeatureIndex => ∏ j : Fin n, k j (e j)) :=
    Finset.measurable_prod _ fun j _ =>
      (Lp.stronglyMeasurable (k j)).measurable.comp (measurable_pi_apply j)
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2
  simp_rw [← Finset.prod_pow]
  exact Integrable.fin_nat_prod fun j => (Lp.memLp (k j)).integrable_sq

/-- Equality of the coordinatewise formula with a product of copies of
Lemma 4.1's map, at the level of representatives of product-measure L² classes. -/
theorem featureTensorTransform_prod_ae {α β : ℝ} {n : ℕ}
    (φ : Fin n → ℝ × ℝ → ℝ)
    (hφ : ∀ j, MemLp (featureTransform (φ j)) 2 (featureMeasure α β)) :
    featureTensorTransform (fun ξ => ∏ j : Fin n, φ j (ξ j))
      =ᵐ[featureTensorMeasure α β n] fun e =>
        ∏ j : Fin n, (hφ j).toLp (featureTransform (φ j)) (e j) := by
  have := featureMeasure_sigmaFinite α β
  have hcoord : ∀ᵐ e ∂featureTensorMeasure α β n, ∀ j : Fin n,
      (hφ j).toLp (featureTransform (φ j)) (e j) = featureTransform (φ j) (e j) :=
    ae_all_iff.2 fun j => (Measure.quasiMeasurePreserving_eval (fun _ : Fin n =>
      featureMeasure α β) j).ae (hφ j).coeFn_toLp
  filter_upwards [hcoord] with e he
  rw [featureTensorTransform_prod]
  exact Finset.prod_congr rfl fun j _ => (he j).symm

theorem featureTensorTransform_prod_memLp {α β : ℝ} {n : ℕ}
    (φ : Fin n → ℝ × ℝ → ℝ)
    (hφ : ∀ j, MemLp (featureTransform (φ j)) 2 (featureMeasure α β)) :
    MemLp (featureTensorTransform (fun ξ => ∏ j : Fin n, φ j (ξ j))) 2
      (featureTensorMeasure α β n) :=
  (featureTensorProduct_memLp (fun j => (hφ j).toLp (featureTransform (φ j)))).ae_eq
    (featureTensorTransform_prod_ae φ hφ).symm

end SWEColored
