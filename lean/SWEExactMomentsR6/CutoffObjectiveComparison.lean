module

public import SWEExactMomentsR6.CutoffControlApproximation
import Mathlib.Tactic

@[expose] public section
set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace SWEColored

private theorem cutoffControl_restrict_memLp {α β : ℝ} (N : ℕ) (f : FeatureSpace α β) :
    MemLp (f : FeatureIndex → ℝ) 2 (cutoffFeatureMeasure α β N) :=
  (Lp.memLp f).mono_measure Measure.restrict_le_self

private noncomputable def restrictControlToCutoff {α β : ℝ} (N : ℕ) (f : FeatureSpace α β) :
    CutoffFeatureSpace α β N :=
  (cutoffControl_restrict_memLp N f).toLp f

private theorem restrictControlToCutoff_coeFn {α β : ℝ} (N : ℕ) (f : FeatureSpace α β) :
    (restrictControlToCutoff N f : FeatureIndex → ℝ) =ᵐ[cutoffFeatureMeasure α β N] f :=
  (cutoffControl_restrict_memLp N f).coeFn_toLp

private theorem restrictControlToCutoff_sub_norm {α β : ℝ} (N : ℕ) (f g : FeatureSpace α β) :
    ‖restrictControlToCutoff N f - restrictControlToCutoff N g‖ ≤ ‖f - g‖ := by
  have hdist : edist (restrictControlToCutoff N f) (restrictControlToCutoff N g) ≤ edist f g := by
    rw [Lp.edist_def, Lp.edist_def, eLpNorm_congr_ae
      ((restrictControlToCutoff_coeFn N f).sub (restrictControlToCutoff_coeFn N g))]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self
  have hfin : edist f g ≠ ∞ := by rw [Lp.edist_dist]; exact ENNReal.ofReal_ne_top
  have h := ENNReal.toReal_mono hfin hdist
  rw [← dist_eq_norm, ← dist_eq_norm, Lp.dist_edist, Lp.dist_edist]
  exact h

private theorem cutoffFeaturePotential_eq_of_full_supported {α β : ℝ} (N : ℕ)
    (f : FeatureSpace α β) (hf : ∀ᵐ e ∂featureMeasure α β, e ∉ cutoffFeatureSet N → f e = 0)
    (t : UnitTime) (x : ℝ) :
    cutoffFeaturePotential α β N (restrictControlToCutoff N f) t x =
      ∫ e, featureKernel (⟨t.val, t.property.1⟩, x) e * f e ∂featureMeasure α β := by
  let K := featureKernel (⟨t.val, t.property.1⟩, x)
  calc
    _ = ∫ e, K e * f e ∂cutoffFeatureMeasure α β N := by
      unfold cutoffFeaturePotential
      apply integral_congr_ae
      filter_upwards [restrictControlToCutoff_coeFn N f] with e he
      change K e * restrictControlToCutoff N f e = K e * f e
      rw [he]
    _ = _ := by
      unfold cutoffFeatureMeasure
      rw [← integral_indicator (measurableSet_cutoffFeatureSet N)]
      apply integral_congr_ae
      filter_upwards [hf] with e he
      by_cases hs : e ∈ cutoffFeatureSet N
      · rw [indicator_of_mem hs]
      · rw [indicator_of_notMem hs, he hs, mul_zero]

/-- On a common larger scale band the original smooth and cutoff potentials
differ uniformly by the feature norm times the full-space control error. -/
theorem cutoffFeaturePotential_smooth_difference {α β : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hβ : β ∈ Ioo (0 : ℝ) 1) (hNorms : CutoffFeatureDerivativeNorms)
    {N B : ℕ} (hN : 2 ≤ N) (hNB : N ≤ B)
    (f : PositiveCutoffControl α β N) (g : PositiveControl)
    (hg : tsupport (controlValue g) ⊆ cutoffFeatureSet B)
    (t : UnitTime) (x : ℝ) :
    |cutoffFeaturePotential α β N f.val t x - unitFeaturePotential α β g t x| ≤
      Real.sqrt (cutoffFeatureDerivativeNormSq α β B 0 0) *
        ‖cutoffControlExtend f.val - controlToLp α β g‖ := by
  let F := cutoffControlExtend f.val
  let G := controlToLp α β g
  have hF : ∀ᵐ e ∂featureMeasure α β, e ∉ cutoffFeatureSet B → F e = 0 := by
    filter_upwards [cutoffControlExtend_coeFn f.val] with e he ho
    have hn : e ∉ cutoffFeatureSet N :=
      fun hn => ho (cutoffFeatureSet_mono (by omega) hNB hn)
    change F e = 0
    rw [show F e = _ from he, indicator_of_notMem hn]
  have hG : ∀ᵐ e ∂featureMeasure α β, e ∉ cutoffFeatureSet B → G e = 0 := by
    filter_upwards [controlToLp_ae α β g] with e he ho
    rw [show G e = _ from he]
    exact Function.notMem_support.mp fun hs => ho (hg (subset_tsupport _ hs))
  have hEf : cutoffFeaturePotential α β B (restrictControlToCutoff B F) t x =
      cutoffFeaturePotential α β N f.val t x :=
    (cutoffFeaturePotential_eq_of_full_supported B F hF t x).trans
      (cutoffFeaturePotential_eq_extend f.val t x).symm
  have hEg : cutoffFeaturePotential α β B (restrictControlToCutoff B G) t x =
      unitFeaturePotential α β g t x := by
    rw [cutoffFeaturePotential_eq_of_full_supported B G hG t x, unitFeaturePotential, featurePotential]
    apply integral_congr_ae
    filter_upwards [controlToLp_ae α β g] with e he
    rw [show G e = _ from he]
  rw [← hEf, ← hEg]
  exact (cutoffFeaturePotential_sub_abs_le hα hβ hNorms (hN.trans hNB) _ _ t x).trans
    (mul_le_mul_of_nonneg_left (restrictControlToCutoff_sub_norm B F G) (Real.sqrt_nonneg _))

private theorem abs_sqrt_sub_le_sqrt_abs {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt |a - b| := by
  apply Real.abs_le_sqrt
  rcases le_total b a with hab | hab
  · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    have h := Real.sqrt_le_sqrt hab
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb,
      mul_nonneg (Real.sqrt_nonneg b) (sub_nonneg.mpr h)]
  · rw [abs_of_nonpos (sub_nonpos.mpr hab)]
    have h := Real.sqrt_le_sqrt hab
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb,
      mul_nonneg (Real.sqrt_nonneg a) (sub_nonneg.mpr h)]

/-- Uniform potential differences control differences of the true growth
functional, with the square-root modulus on unit time. -/
theorem spatialPhi_abs_sub_le_sqrt {V W : UnitTime → ℝ → ℝ}
    (hV : PotentialHypA V) (hW : PotentialHypA W) {d : ℝ}
    (hd : ∀ t x, |V t x - W t x| ≤ d) :
    |spatialPhi V - spatialPhi W| ≤ Real.sqrt d := by
  let μ : Measure UnitTime := (volume : Measure ℝ).comap Subtype.val
  have hμ : μ Set.univ = 1 := by
    unfold μ
    rw [Measure.comap_apply _ Subtype.val_injective
      (fun _ hs => (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.mpr hs)
      _ MeasurableSet.univ, image_univ, Subtype.range_coe, Real.volume_Icc]
    norm_num
  let _ : IsProbabilityMeasure μ := ⟨hμ⟩
  obtain ⟨BV, _, hBV⟩ := hV.bounded
  obtain ⟨BW, _, hBW⟩ := hW.bounded
  have hdt (t : UnitTime) : |Real.sqrt (spatialLambda (V t)) - Real.sqrt (spatialLambda (W t))| ≤
      Real.sqrt d := by
    have hv : Measurable (V t) := (hV.smoothSpace t).continuous.measurable
    have hw : Measurable (W t) := (hW.smoothSpace t).continuous.measurable
    have hbV (x : ℝ) : |V t x| ≤ BV := by rw [abs_of_nonneg (hV.nonneg t x)]; exact hBV t x
    have hbW (x : ℝ) : |W t x| ≤ BW := by rw [abs_of_nonneg (hW.nonneg t x)]; exact hBW t x
    apply (abs_sqrt_sub_le_sqrt_abs (spatialLambda_nonneg _ _ hv hbV (hV.nonneg t))
      (spatialLambda_nonneg _ _ hw hbW (hW.nonneg t))).trans
    exact Real.sqrt_le_sqrt (spatialLambda_lipschitz _ _ _ _ _ hv hw hbV hbW (hd t))
  change |(∫ t, Real.sqrt (spatialLambda (V t)) ∂μ) -
    (∫ t, Real.sqrt (spatialLambda (W t)) ∂μ)| ≤ _
  rw [← integral_sub hV.phi_integrable hW.phi_integrable, ← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  have hi : Integrable (fun _ : UnitTime => Real.sqrt d) μ := integrable_const _
  have hiV : Integrable (fun t => Real.sqrt (spatialLambda (V t))) μ := hV.phi_integrable
  have hiW : Integrable (fun t => Real.sqrt (spatialLambda (W t))) μ := hW.phi_integrable
  have hiD : Integrable
      (fun t => ‖Real.sqrt (spatialLambda (V t)) - Real.sqrt (spatialLambda (W t))‖) μ := by
    simpa only [Pi.sub_apply] using (hiV.sub hiW).norm
  calc
    _ ≤ ∫ _ : UnitTime, Real.sqrt d ∂μ :=
      integral_mono hiD hi (fun t => by simpa only [Real.norm_eq_abs] using hdt t)
    _ = _ := by rw [integral_const, measureReal_def, hμ, ENNReal.toReal_one, one_smul]

/-- Each original cutoff control has objective at most D. The same
larger band is used for all smooth approximants of the zero extension. -/
theorem cutoffControlObjective_le_global {α β : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hβ : β ∈ Ioo (0 : ℝ) 1) (hNorms : CutoffFeatureDerivativeNorms)
    (hglobal : BddAbove (Set.range fun f =>
      controlObjective α β f (unitFeaturePotential_hypA α β f)))
    {N : ℕ} (hN : 2 ≤ N) (f : PositiveCutoffControl α β N) :
    cutoffControlObjective α β N f ≤ variationalConstant α β (unitFeaturePotential_hypA α β) hglobal := by
  let err (n : ℕ) := (1 : ℝ) / ((n+1 : ℕ) : ℝ)
  have herr (n : ℕ) : 0 < err n := by dsimp [err]; positivity
  have helim : Tendsto err atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)
  choose g hgBand hgDist using fun n : ℕ => exists_smooth_cutoffControl_approx hN f (herr n)
  let G (n : ℕ) := controlToLp α β (g n)
  let F := cutoffControlExtend f.val
  let V := cutoffFeaturePotential α β N f.val
  let W (n : ℕ) := unitFeaturePotential α β (g n)
  let C := Real.sqrt (cutoffFeatureDerivativeNormSq α β (4*N) 0 0)
  have hδ : Tendsto (fun n => ‖F - G n‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ => norm_nonneg _) hgDist helim
  have hGL : Tendsto G atTop (𝓝 F) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    convert hδ using 1
    funext n
    rw [dist_comm, dist_eq_norm]
  have hmod : Tendsto (fun n => Real.sqrt (C * ‖F - G n‖)) atTop (𝓝 0) := by
    have he := (hδ.const_mul C).sqrt
    simpa only [mul_zero, Real.sqrt_zero] using he
  have hΦ : Tendsto (fun n => spatialPhi (W n)) atTop (𝓝 (spatialPhi V)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun _ => dist_nonneg) _ hmod
    intro n
    rw [dist_comm, Real.dist_eq]
    refine spatialPhi_abs_sub_le_sqrt (cutoffFeaturePotential_hypA hα hβ hNorms hN f)
      (unitFeaturePotential_hypA α β (g n)) ?_
    exact cutoffFeaturePotential_smooth_difference hα hβ hNorms hN (by omega) f (g n) (hgBand n)
  have hcost : Tendsto (fun n => ‖G n‖ ^ 2 / 2) atTop (𝓝 (‖F‖ ^ 2 / 2)) :=
    (hGL.norm.pow _).div_const _
  have hJ : Tendsto (fun n => controlObjective α β (g n) (unitFeaturePotential_hypA α β (g n)))
      atTop (𝓝 (cutoffControlObjective α β N f)) := by
    simpa only [cutoffControlObjective, controlObjective, V, W, G, F, cutoffControlExtend_norm] using
      hΦ.sub hcost
  exact le_of_tendsto' hJ fun n =>
    controlObjective_le_variationalConstant α β (unitFeaturePotential_hypA α β) hglobal (g n)

/-- The bounded global range and smooth approximation give boundedness
above of the actual cutoff range before taking its supremum. -/
theorem cutoffControlObjective_range_bddAbove {α β : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (hβ : β ∈ Ioo (0 : ℝ) 1)
    (hNorms : CutoffFeatureDerivativeNorms)
    (hglobal : BddAbove (Set.range fun f =>
      controlObjective α β f (unitFeaturePotential_hypA α β f)))
    {N : ℕ} (hN : 2 ≤ N) :
    BddAbove (Set.range (cutoffControlObjective α β N)) := by
  refine ⟨variationalConstant α β (unitFeaturePotential_hypA α β) hglobal, ?_⟩
  rintro _ ⟨f, rfl⟩
  exact cutoffControlObjective_le_global hα hβ hNorms hglobal hN f

/-- The paper's actual cutoff variational constant is at most the actual
global variational constant. -/
theorem cutoffVariationalConstant_le_global {α β : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (hβ : β ∈ Ioo (0 : ℝ) 1)
    (hNorms : CutoffFeatureDerivativeNorms)
    (hglobal : BddAbove (Set.range fun f =>
      controlObjective α β f (unitFeaturePotential_hypA α β f)))
    {N : ℕ} (hN : 2 ≤ N) :
    cutoffVariationalConstant α β N (cutoffControlObjective_range_bddAbove hα hβ hNorms hglobal hN) ≤
      variationalConstant α β (unitFeaturePotential_hypA α β) hglobal := by
  unfold cutoffVariationalConstant
  apply csSup_le (cutoffControlObjective_range_nonempty α β N)
  rintro _ ⟨f, rfl⟩
  exact cutoffControlObjective_le_global hα hβ hNorms hglobal hN f

end SWEColored
