module

public import SWEExactMomentsR6.WaveUniformLower
public import SWEExactMomentsR6.OrderedFeatureTransport
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Tactic

@[expose] public section
set_option autoImplicit false

open MeasureTheory Set Filter SWER5
open scoped ContDiff Topology

namespace SWEColored

private noncomputable def gaussianAmplitude (a : Ioi (0 : ℝ)) : ℝ :=
  (4 * (a : ℝ) / Real.pi) ^ (1 / 4 : ℝ)

private theorem continuous_gaussianAmplitude : Continuous gaussianAmplitude :=
  (((continuous_const.mul continuous_subtype_val).div_const _).rpow_const
    (fun _ => Or.inr (by norm_num)))

private theorem gaussianAmplitude_nonneg (a : Ioi (0 : ℝ)) : 0 ≤ gaussianAmplitude a := by
  have ha : 0 < (a : ℝ) := a.property
  unfold gaussianAmplitude
  positivity

private theorem abs_gaussianFeature_le_amplitude (a : Ioi (0 : ℝ)) (x : ℝ) :
    |gaussianFeature a x| ≤ gaussianAmplitude a := by
  have ha : 0 < (a : ℝ) := a.property
  change |gaussianAmplitude a * Real.exp (-2 * a * x ^ 2)| ≤ _
  rw [abs_of_nonneg (mul_nonneg (gaussianAmplitude_nonneg a) (Real.exp_nonneg _))]
  apply mul_le_of_le_one_right (gaussianAmplitude_nonneg a)
  exact Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg ha.le (sq_nonneg x)])

private theorem hasDerivAt_gaussianFeature (a : Ioi (0 : ℝ)) (x : ℝ) :
    HasDerivAt (gaussianFeature a)
      (gaussianAmplitude a * ((-4 * (a : ℝ) * x) * Real.exp (-2 * a * x ^ 2))) x := by
  let u (y : ℝ) := -2 * (a : ℝ) * y ^ 2
  have hu : HasDerivAt u (-2 * (a : ℝ) * (2 * x ^ 1 * 1)) x :=
    ((hasDerivAt_id x).pow 2).const_mul (-2 * (a : ℝ))
  have he : -2 * (a : ℝ) * (2 * x ^ 1 * 1) = -4 * (a : ℝ) * x := by ring
  rw [he] at hu
  have h := hu.exp.const_mul (gaussianAmplitude a)
  change HasDerivAt (fun y : ℝ => gaussianAmplitude a * Real.exp (u y))
    (gaussianAmplitude a * ((-4 * (a : ℝ) * x) * Real.exp (u x))) x
  rw [mul_comm (-4 * (a : ℝ) * x) (Real.exp (u x))]
  exact h

private noncomputable def gaussianSlopeBound (a : Ioi (0 : ℝ)) : ℝ :=
  gaussianAmplitude a * (4 * (a : ℝ) + 2)

private theorem continuous_gaussianSlopeBound : Continuous gaussianSlopeBound :=
  continuous_gaussianAmplitude.mul ((continuous_const.mul continuous_subtype_val).add continuous_const)

private theorem gaussianSlopeBound_nonneg (a : Ioi (0 : ℝ)) : 0 ≤ gaussianSlopeBound a := by
  have ha : 0 < (a : ℝ) := a.property
  exact mul_nonneg (gaussianAmplitude_nonneg a) (by positivity)

private theorem abs_deriv_gaussianFeature_le (a : Ioi (0 : ℝ)) (x : ℝ) :
    |deriv (gaussianFeature a) x| ≤ gaussianSlopeBound a := by
  have ha : 0 < (a : ℝ) := a.property
  have hs : 0 ≤ 2 * (a : ℝ) * x ^ 2 := by positivity
  have hexp : Real.exp (-(2 * (a : ℝ) * x ^ 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)
  have hdecay : (2 * (a : ℝ) * x ^ 2) * Real.exp (-(2 * (a : ℝ) * x ^ 2)) ≤ 1 := by
    calc
      _ ≤ Real.exp (2 * (a : ℝ) * x ^ 2) * Real.exp (-(2 * (a : ℝ) * x ^ 2)) :=
        mul_le_mul_of_nonneg_right
          ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) (Real.exp_nonneg _)
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hx : |x| ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg (|x| - 1), sq_abs x]
  rw [(hasDerivAt_gaussianFeature a x).deriv, abs_mul, abs_mul,
    abs_of_nonneg (gaussianAmplitude_nonneg a), abs_of_nonneg (Real.exp_nonneg _)]
  unfold gaussianSlopeBound
  apply mul_le_mul_of_nonneg_left _ (gaussianAmplitude_nonneg a)
  rw [abs_mul, abs_mul, abs_of_neg (by norm_num : (-4 : ℝ) < 0), abs_of_pos ha,
    show -2 * (a : ℝ) * x ^ 2 = -(2 * (a : ℝ) * x ^ 2) by ring]
  rw [show -(-4 : ℝ) = 4 by norm_num]
  change 4 * (a : ℝ) * |x| * Real.exp (-(2 * (a : ℝ) * x ^ 2)) ≤ 4 * (a : ℝ) + 2
  calc
    _ ≤ (4 * (a : ℝ) * (1 + x ^ 2)) * Real.exp (-(2 * (a : ℝ) * x ^ 2)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hx (by positivity)) (Real.exp_nonneg _)
    _ = 4 * (a : ℝ) * Real.exp (-(2 * (a : ℝ) * x ^ 2)) +
        2 * ((2 * (a : ℝ) * x ^ 2) * Real.exp (-(2 * (a : ℝ) * x ^ 2))) := by ring
    _ ≤ _ := by
      have h₁ := mul_le_mul_of_nonneg_left hexp (show 0 ≤ 4 * (a : ℝ) by positivity)
      have h₂ := mul_le_mul_of_nonneg_left hdecay (show (0 : ℝ) ≤ 2 by norm_num)
      linarith

private theorem gaussianFeature_lipschitz_bound (a : Ioi (0 : ℝ)) (x y : ℝ) :
    |gaussianFeature a x - gaussianFeature a y| ≤ gaussianSlopeBound a * |x - y| := by
  simpa only [Real.norm_eq_abs] using
    (Convex.norm_image_sub_le_of_norm_deriv_le
      (s := univ) (fun z _ => (hasDerivAt_gaussianFeature a z).differentiableAt)
      (fun z _ => by simpa only [Real.norm_eq_abs] using abs_deriv_gaussianFeature_le a z)
      convex_univ (mem_univ y) (mem_univ x))

private noncomputable def rawGaussianDerivative : ℕ → ℝ × ℝ → ℝ
  | 0 => fun q => Real.exp (-2 * q.1 * q.2 ^ 2)
  | n+1 => fun q => fderiv ℝ (rawGaussianDerivative n) q (0, 1)

private theorem contDiff_rawGaussianDerivative (n : ℕ) :
    ContDiff ℝ ∞ (rawGaussianDerivative n) := by
  induction n with
  | zero =>
    unfold rawGaussianDerivative
    fun_prop
  | succ n ih =>
    exact (ih.fderiv_right (by simp)).clm_apply contDiff_const

private theorem hasDerivAt_rawGaussianDerivative (n : ℕ) (a b x : ℝ) :
    HasDerivAt (fun v => rawGaussianDerivative n (a, v - b))
      (rawGaussianDerivative (n+1) (a, x - b)) x := by
  have h₁ : HasDerivAt (fun _ : ℝ => a) 0 x := hasDerivAt_const _ _
  have h₂ : HasDerivAt (fun v : ℝ => v - b) 1 x := (hasDerivAt_id x).sub_const _
  have hd := ((contDiff_rawGaussianDerivative n).differentiable (by simp) (a, x - b)).hasFDerivAt
  exact hd.comp_hasDerivAt x (h₁.prodMk h₂)

/-- The iterated displacement derivative of the Gaussian feature is
continuous jointly with the positive scale. -/
theorem continuous_iteratedDeriv_gaussianFeature (n : ℕ) :
    Continuous (fun q : Ioi (0 : ℝ) × ℝ => iteratedDeriv n (gaussianFeature q.1) q.2) := by
  have he (m : ℕ) (a : Ioi (0 : ℝ)) :
      iteratedDeriv m (gaussianFeature a) =
        fun x => gaussianAmplitude a * rawGaussianDerivative m (a, x) := by
    induction m with
    | zero => rw [iteratedDeriv_zero]; rfl
    | succ m ih =>
      rw [iteratedDeriv_succ, ih]
      funext x
      have h := (hasDerivAt_rawGaussianDerivative m a 0 x).const_mul (gaussianAmplitude a)
      simpa only [sub_zero] using h.deriv
  simp_rw [he]
  exact (continuous_gaussianAmplitude.comp continuous_fst).mul
    ((contDiff_rawGaussianDerivative n).continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))

private theorem smooth_integral_of_compact_support {E : Type*} [TopologicalSpace E] [T2Space E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    {K : Set E} (hK : IsCompact K)
    (F : ℕ → ℝ × E → ℝ) (hF : ∀ n, Continuous (F n))
    (hsupp : ∀ n x e, e ∉ K → F n (x, e) = 0)
    (hderiv : ∀ n x e, HasDerivAt (fun y => F n (y, e)) (F (n+1) (x, e)) x) :
    ContDiff ℝ ∞ (fun x : ℝ => ∫ e, F 0 (x, e) ∂μ) := by
  let G (n : ℕ) (x : ℝ) := ∫ e, F n (x, e) ∂μ
  have hcont (n : ℕ) (x : ℝ) : Continuous (fun e : E => F n (x, e)) :=
    (hF n).comp (continuous_const.prodMk continuous_id)
  have hi (n : ℕ) (x : ℝ) : Integrable (fun e : E => F n (x, e)) μ :=
    (hcont n x).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hK fun e he => by
        by_contra h
        exact he (hsupp n x e h))
  have hG (n : ℕ) (x : ℝ) : HasDerivAt (G n) (G (n+1) x) x := by
    let s := Icc (x - 1) (x + 1)
    have hx : s ∈ 𝓝 x := Icc_mem_nhds (sub_lt_self x zero_lt_one) (lt_add_of_pos_right x zero_lt_one)
    obtain ⟨B, hB⟩ := (isCompact_Icc.prod hK : IsCompact (s ×ˢ K)).exists_bound_of_continuousOn
      (hF (n+1)).continuousOn
    let bound : E → ℝ := K.indicator (fun _ => B)
    have hb : Integrable bound μ :=
      (integrableOn_const (C := B) (hK.measure_lt_top : μ K < ⊤).ne).integrable_indicator hK.measurableSet
    have hmeas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (fun e : E => F n (y, e)) μ :=
      Eventually.of_forall fun y => (hcont n y).measurable.aestronglyMeasurable
    have hB' : ∀ᵐ e ∂μ, ∀ y ∈ s, ‖F (n+1) (y, e)‖ ≤ bound e :=
      Eventually.of_forall fun e y hy => by
        by_cases he : e ∈ K
        · simpa only [bound, indicator_of_mem he] using hB (y,e) ⟨hy, he⟩
        · simp [bound, he, hsupp _ _ _ he]
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun y e => F n (y,e)) (F' := fun y e => F (n+1) (y,e)) hx hmeas (hi n x)
      (hcont (n+1) x).measurable.aestronglyMeasurable hB' hb
      (Eventually.of_forall fun e y _ => hderiv n y e)).2
  have he (n : ℕ) : iteratedDeriv n (G 0) = G n := by
    induction n with
    | zero => rw [iteratedDeriv_zero]
    | succ n ih =>
      rw [iteratedDeriv_succ, ih]
      exact funext fun x => (hG n x).deriv
  apply contDiff_of_differentiable_iteratedDeriv
  intro n _
  rw [he n]
  exact fun x => (hG n x).differentiableAt

private theorem contDiff_unitFeaturePotential_space (α β : ℝ) (f : PositiveControl) (t : UnitTime) :
    ContDiff ℝ ∞ (unitFeaturePotential α β f t) := by
  have := featureMeasure_finiteOnCompacts α β
  let F (n : ℕ) (q : ℝ × FeatureIndex) :=
    (gaussianFeature q.2.1.1 ((t : ℝ) - q.2.1.2) *
      gaussianAmplitude q.2.2.1 * controlValue f q.2) *
        rawGaussianDerivative n (q.2.2.1, q.1 - q.2.2.2)
  have hF (n : ℕ) : Continuous (F n) := by
    have htime : Continuous (fun e : FeatureIndex => gaussianFeature e.1.1 ((t : ℝ) - e.1.2)) := by
      unfold gaussianFeature
      have ha : Continuous (fun e : FeatureIndex => (e.1.1 : ℝ)) :=
        continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
      fun_prop (disch := norm_num)
    have hspace : Continuous (fun q : ℝ × FeatureIndex =>
        ((q.2.2.1 : ℝ), q.1 - q.2.2.2)) :=
      (continuous_subtype_val.comp (continuous_fst.comp (continuous_snd.comp continuous_snd))).prodMk
        (continuous_fst.sub (continuous_snd.comp (continuous_snd.comp continuous_snd)))
    have hc : Continuous (fun e : FeatureIndex => gaussianAmplitude e.2.1) :=
      continuous_gaussianAmplitude.comp (continuous_fst.comp continuous_snd)
    exact (((htime.mul hc).mul (controlValue_continuous f)).comp continuous_snd).mul
      ((contDiff_rawGaussianDerivative n).continuous.comp hspace)
  have hs (n : ℕ) (x : ℝ) (e : FeatureIndex) (he : e ∉ tsupport (controlValue f)) :
      F n (x,e) = 0 := by
    have hc : controlValue f e = 0 := Function.notMem_support.mp (fun h => he (subset_tsupport _ h))
    simp [F, hc]
  have hd (n : ℕ) (x : ℝ) (e : FeatureIndex) :
      HasDerivAt (fun y => F n (y,e)) (F (n+1) (x,e)) x :=
    (hasDerivAt_rawGaussianDerivative n e.2.1 e.2.2 x).const_mul
      (gaussianFeature e.1.1 ((t : ℝ) - e.1.2) * gaussianAmplitude e.2.1 * controlValue f e)
  have h := smooth_integral_of_compact_support (μ := featureMeasure α β)
    (controlValue_hasCompactSupport f) F hF hs hd
  have he : (fun x : ℝ => ∫ e, F 0 (x,e) ∂featureMeasure α β) = unitFeaturePotential α β f t := by
    funext x
    unfold unitFeaturePotential featurePotential
    apply integral_congr_ae
    exact Eventually.of_forall fun e => by
      simp only [F, rawGaussianDerivative, featureKernel]
      change _ = gaussianFeature e.1.1 ((t : ℝ) - e.1.2) *
        (gaussianAmplitude e.2.1 * Real.exp (-2 * e.2.1 * (x - e.2.2) ^ 2)) * controlValue f e
      ring
  rwa [he] at h

private theorem measurable_unitFeaturePotential (α β : ℝ) (f : PositiveControl) :
    Measurable (fun z : UnitTime × ℝ => unitFeaturePotential α β f z.1 z.2) := by
  have := featureMeasure_sigmaFinite α β
  have hF : Measurable (fun z : (ℝ × ℝ) × FeatureIndex =>
      observationFeature z.1 z.2 * controlValue f z.2) :=
    measurable_observationFeature.mul ((controlValue_continuous f).measurable.comp measurable_snd)
  have h := (hF.stronglyMeasurable.integral_prod_right' (ν := featureMeasure α β)).measurable
  have he (z : UnitTime × ℝ) :
      unitFeaturePotential α β f z.1 z.2 =
        ∫ e, observationFeature (z.1.val, z.2) e * controlValue f e ∂featureMeasure α β := by
    simp only [unitFeaturePotential, featurePotential, observationFeature_of_nonneg (z.1.val, z.2) z.1.property.1]
  simp_rw [he]
  exact h.comp ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)

private theorem integrable_featureControl_majorant (α β : ℝ) (f : PositiveControl)
    {g : FeatureIndex → ℝ} (hg : Continuous g) :
    Integrable (fun e => g e * |controlValue f e|) (featureMeasure α β) := by
  have := featureMeasure_finiteOnCompacts α β
  exact (hg.mul (controlValue_continuous f).abs).integrable_of_hasCompactSupport
    (controlValue_hasCompactSupport f).abs.mul_left

private theorem unitFeaturePotential_bounded (α β : ℝ) (f : PositiveControl) :
    ∃ B > 0, ∀ t x, unitFeaturePotential α β f t x ≤ B := by
  let g (e : FeatureIndex) := gaussianAmplitude e.1.1 * gaussianAmplitude e.2.1
  have hg : Continuous g :=
    (continuous_gaussianAmplitude.comp (continuous_fst.comp continuous_fst)).mul
      (continuous_gaussianAmplitude.comp (continuous_fst.comp continuous_snd))
  let B := ∫ e, g e * |controlValue f e| ∂featureMeasure α β
  refine ⟨max B 1, zero_lt_one.trans_le (le_max_right _ _), fun t x => ?_⟩
  apply le_trans _ (le_max_left B 1)
  unfold B unitFeaturePotential featurePotential
  apply integral_mono (featurePotential_integrable α β f _) (integrable_featureControl_majorant α β f hg)
  intro e
  apply le_trans (le_abs_self _)
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  unfold featureKernel g
  rw [abs_mul]
  exact mul_le_mul (abs_gaussianFeature_le_amplitude _ _) (abs_gaussianFeature_le_amplitude _ _)
    (abs_nonneg _) (gaussianAmplitude_nonneg _)

private theorem unitFeaturePotential_lipschitz_time (α β : ℝ) (f : PositiveControl) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t s : UnitTime) (x : ℝ),
      |unitFeaturePotential α β f t x - unitFeaturePotential α β f s x| ≤ C * |(t : ℝ) - s| := by
  let g (e : FeatureIndex) := gaussianSlopeBound e.1.1 * gaussianAmplitude e.2.1
  have hg : Continuous g :=
    (continuous_gaussianSlopeBound.comp (continuous_fst.comp continuous_fst)).mul
      (continuous_gaussianAmplitude.comp (continuous_fst.comp continuous_snd))
  let C := ∫ e, g e * |controlValue f e| ∂featureMeasure α β
  have hC : 0 ≤ C := integral_nonneg fun e =>
    mul_nonneg (mul_nonneg (gaussianSlopeBound_nonneg _) (gaussianAmplitude_nonneg _)) (abs_nonneg _)
  refine ⟨C, hC, fun t s x => ?_⟩
  let F (t : UnitTime) (e : FeatureIndex) :=
    featureKernel (⟨t.val, t.property.1⟩, x) e * controlValue f e
  have hi (t : UnitTime) : Integrable (F t) (featureMeasure α β) :=
    featurePotential_integrable α β f (⟨t.val, t.property.1⟩, x)
  have hd (e : FeatureIndex) :
      ‖F t e - F s e‖ ≤ (g e * |controlValue f e|) * |(t : ℝ) - s| := by
    unfold F featureKernel
    rw [← sub_mul, ← sub_mul, Real.norm_eq_abs, abs_mul, abs_mul]
    have ht := gaussianFeature_lipschitz_bound e.1.1 ((t : ℝ) - e.1.2) ((s : ℝ) - e.1.2)
    rw [sub_sub_sub_cancel_right] at ht
    have hs := abs_gaussianFeature_le_amplitude e.2.1 (x - e.2.2)
    calc
      _ ≤ (gaussianSlopeBound e.1.1 * |(t : ℝ) - s| * gaussianAmplitude e.2.1) *
          |controlValue f e| :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul ht hs (abs_nonneg _) (mul_nonneg (gaussianSlopeBound_nonneg _) (abs_nonneg _)))
          (abs_nonneg _)
      _ = _ := by unfold g; ring
  change |(∫ e, F t e ∂featureMeasure α β) - (∫ e, F s e ∂featureMeasure α β)| ≤ _
  rw [← integral_sub (hi t) (hi s), ← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  unfold C
  rw [← integral_mul_const]
  exact integral_mono ((hi t).sub (hi s)).norm
    ((integrable_featureControl_majorant α β f hg).mul_const _) hd

/-- Lemma 7.1 for the actual positive smooth compactly supported feature
controls, with a uniform-in-space linear time modulus. -/
theorem unitFeaturePotential_hypA (α β : ℝ) (f : PositiveControl) :
    PotentialHypA (unitFeaturePotential α β f) := by
  refine ⟨measurable_unitFeaturePotential α β f,
    fun t x => featurePotential_nonneg α β f (⟨t.val, t.property.1⟩, x),
    unitFeaturePotential_bounded α β f, contDiff_unitFeaturePotential_space α β f, ?_⟩
  obtain ⟨C, hC, hLip⟩ := unitFeaturePotential_lipschitz_time α β f
  refine ⟨fun u => C * u, fun _ _ _ _ h => mul_le_mul_of_nonneg_left h hC,
    fun u hu => mul_nonneg hC hu.1, mul_zero _, ?_, hLip⟩
  have h : Continuous (fun u : ℝ => C * u) := continuous_const.mul continuous_id
  have ht : Tendsto (fun u : ℝ => C * u) (𝓝[>] (0 : ℝ)) (𝓝 (C * 0)) :=
    h.continuousAt.continuousWithinAt
  simpa only [mul_zero] using ht

/-- The uniform lower threshold for the original feature potentials,
with their Hypothesis A supplied by the proved Lemma 7.1. -/
theorem WaveMomentModel.attenuatedEndpoint_uniformLower_feature
    {α β : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (M : WaveMomentModel α β Ω P)
    {hα : 0 < α} {hα₁ : α < 1} {hβ : 0 < β} {hβ₁ : β < 1}
    (hLaw : M.RescalingLaw) (hCompare : M.ExtendedMomentComparison)
    (hChaos : M.AttenuatedChaosExpansion hα hα₁ hβ hβ₁)
    (hG : M.IsonormalLaws) (hW : M.WienerIsometry) (hWick : M.WickExpansion hG)
    (hGrowth : DeterministicWaveGrowth)
    (hbounded : BddAbove (Set.range fun f =>
      controlObjective α β f (unitFeaturePotential_hypA α β f)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R → ∀ p : ℝ, 2 ≤ p →
      variationalConstant α β (unitFeaturePotential_hypA α β) hbounded - ε ≤
        Real.log (lpNorm (M.endpoint (attenuatedCovariance α β p) R) (ENNReal.ofReal p) P) / R :=
  M.attenuatedEndpoint_uniformLower hLaw hCompare hChaos hG hW hWick hGrowth
    (unitFeaturePotential_hypA α β) hbounded hε

end SWEColored
