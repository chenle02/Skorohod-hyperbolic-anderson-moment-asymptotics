module

public import SWEExactMomentsR6.ColoredVariational
public import SWEExactMomentsR6.DeterministicWaveSeries
public import SWEExactMomentsR6.WaveGaussianLower
import Mathlib.Tactic

@[expose] public section
set_option autoImplicit false

open MeasureTheory Set Filter SWER6Amplitude
open scoped ENNReal Topology BigOperators

namespace SWEColored

variable {α β : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private def finalUnitTime : UnitTime := ⟨1, by simp⟩

private theorem featurePowerTensor_ae {n : ℕ} {h : FeatureSpace α β}
    {f : FeatureIndex → ℝ} (hf : (h : FeatureIndex → ℝ) =ᵐ[featureMeasure α β] f) :
    (featurePowerTensor α β n h : (Fin n → FeatureIndex) → ℝ) =ᵐ[featureTensorMeasure α β n]
      fun e => ∏ j : Fin n, f (e j) := by
  have := featureMeasure_sigmaFinite α β
  have hcoord : ∀ᵐ e ∂featureTensorMeasure α β n, ∀ j : Fin n, h (e j) = f (e j) :=
    ae_all_iff.2 fun j => (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => featureMeasure α β) j).ae hf
  filter_upwards [(featurePower_memLp α β n h).coeFn_toLp, hcoord] with e he hc
  exact he.trans (Finset.prod_congr rfl fun j _ => hc j)

private theorem featurePowerTensor_mem_symmetric (n : ℕ) (h : FeatureSpace α β) :
    featurePowerTensor α β n h ∈ SymmetricFeatureTensor α β n := by
  rw [mem_symmetricFeatureTensor]
  intro σ
  let T := featurePowerTensor α β n h
  have he : (T : (Fin n → FeatureIndex) → ℝ) =ᵐ[featureTensorMeasure α β n]
      fun e => ∏ j : Fin n, h (e j) := featurePowerTensor_ae Filter.EventuallyEq.rfl
  apply Lp.ext
  filter_upwards [featureTensorPerm_apply_ae α β σ T, he,
    (measurePreserving_featurePerm α β σ).quasiMeasurePreserving.ae he] with e hσ h₁ h₂
  change featureTensorPerm α β σ T e = T e
  rw [hσ, h₂, h₁]
  exact (Fintype.prod_equiv σ (fun j => h (e (σ j))) (fun j => h (e j)) (fun _ => rfl))

private theorem inner_symmetrizeFeatureTensor {n : ℕ} (f g : FeatureTensor α β n)
    (hg : g ∈ SymmetricFeatureTensor α β n) :
    @inner ℝ _ _ (symmetrizeFeatureTensor α β f : FeatureTensor α β n) g = @inner ℝ _ _ f g := by
  classical
  have hfix := (mem_symmetricFeatureTensor α β g).1 hg
  have he (σ : Equiv.Perm (Fin n)) :
      @inner ℝ _ _ (featureTensorPerm α β σ f) g = @inner ℝ _ _ f g := by
    nth_rw 1 [← hfix σ]
    exact (featureTensorPerm α β σ).inner_map_map f g
  change @inner ℝ _ _ ((n.factorial : ℝ)⁻¹ •
    ∑ σ : Equiv.Perm (Fin n), featureTensorPerm α β σ f) g = _
  simp only [real_inner_smul_left, sum_inner, he, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

private theorem observationFeature_nonnegative (ξ : ℝ × ℝ) (e : FeatureIndex) :
    0 ≤ observationFeature ξ e := by
  have ha : 0 < (e.1.1 : ℝ) := e.1.1.property
  have hb : 0 < (e.2.1 : ℝ) := e.2.1.property
  unfold observationFeature featureKernel SWER5.gaussianFeature
  positivity

private theorem controlValue_nonnegative (f : PositiveControl) (e : FeatureIndex) :
    0 ≤ controlValue f e :=
  f.property.2.2.2 _ ⟨⟨e.1.1.property, Set.mem_univ _⟩, ⟨e.2.1.property, Set.mem_univ _⟩⟩

private theorem unit_endpoint_integral_restrict {n : ℕ} {R : ℝ}
    (F : (Fin n → ℝ × ℝ) → ℝ) :
    (∫ ξ, orderedWaveKernel R ξ (1, 0) * F ξ ∂orderedChainMeasure (Ici 0) n) =
      ∫ ξ, orderedWaveKernel R ξ (1, 0) * F ξ ∂orderedChainMeasure (Icc 0 1) n := by
  let m : Measure (ℝ × ℝ) := ((volume : Measure ℝ).restrict (Ici 0)).prod volume
  let box : Set (ℝ × ℝ) := Icc 0 1 ×ˢ univ
  let s : Set (Fin n → ℝ × ℝ) := univ.pi fun _ => box
  have hm : m.restrict box = ((volume : Measure ℝ).restrict (Icc 0 1)).prod volume := by
    dsimp [m, box]
    rw [← Measure.prod_restrict, Measure.restrict_univ, Measure.restrict_restrict measurableSet_Icc,
      Set.inter_eq_left.mpr (show Icc (0 : ℝ) 1 ⊆ Ici 0 from fun _ hx => hx.1)]
  have hs : (orderedChainMeasure (Ici 0) n).restrict s = orderedChainMeasure (Icc 0 1) n := by
    change (Measure.pi fun _ : Fin n => m).restrict s = _
    rw [Measure.restrict_pi_pi]
    simp only [hm, orderedChainMeasure]
  rw [← hs]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro ξ hξ
  have hz : orderedWaveKernel R ξ (1, 0) = 0 := by
    by_contra hw
    exact hξ (Set.mem_univ_pi.mpr fun j => ⟨orderedWaveKernel_endpoint_mem_Icc ξ hw j, mem_univ _⟩)
  simp [hz]

/-- Pairing the transported ordered kernel with a pure control tensor
gives the actual deterministic Duhamel coefficient. -/
theorem orderedFeatureTensor_control_inner {R : ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (hβ : 0 < β) (hβ₁ : β < 1)
    (hR : 0 < R) (n : ℕ) (f : PositiveControl) :
    @inner ℝ _ _ (orderedFeatureTensor hα hα₁ hβ hβ₁ hR n)
      (featurePowerTensor α β n (controlToLp α β f)) =
      deterministicWaveCoefficient R (unitFeaturePotential α β f) n ⟨1, by simp⟩ 0 := by
  let μ := orderedChainMeasure (Ici 0) n
  let ν := featureTensorMeasure α β n
  have : SigmaFinite μ := by unfold μ orderedChainMeasure; infer_instance
  have : SigmaFinite (featureMeasure α β) := featureMeasure_sigmaFinite α β
  have : SigmaFinite ν := by unfold ν featureTensorMeasure; infer_instance
  let w (ξ : Fin n → ℝ × ℝ) := orderedWaveKernel R ξ (1, 0)
  let c (e : Fin n → FeatureIndex) := ∏ j : Fin n, controlValue f (e j)
  let F (z : (Fin n → ℝ × ℝ) × (Fin n → FeatureIndex)) :=
    w z.1 * ∏ j : Fin n, (observationFeature (z.1 j) (z.2 j) * controlValue f (z.2 j))
  let k := orderedFeatureTensor hα hα₁ hβ hβ₁ hR n
  let g := featurePowerTensor α β n (controlToLp α β f)
  have hae : (fun e => g e * k e) =ᵐ[ν] fun e => orderedFeatureKernel n R e * c e := by
    filter_upwards [orderedFeatureTensor_coeFn hα hα₁ hβ hβ₁ hR n,
      featurePowerTensor_ae (n := n) (controlToLp_ae α β f)] with e hk hg
    rw [show k e = _ from hk, show g e = _ from hg, mul_comm]
  have hL2 : Integrable (fun e => orderedFeatureKernel n R e * c e) ν := by
    apply Integrable.congr _ hae
    simpa only [RCLike.inner_apply, conj_trivial] using (L2.integrable_inner (𝕜 := ℝ) k g)
  have hmf : Measurable F := by
    have hw : Measurable w :=
      (measurable_orderedWaveKernel n R).comp (measurable_id.prodMk measurable_const)
    have hfactor (j : Fin n) : Measurable (fun z : (Fin n → ℝ × ℝ) × (Fin n → FeatureIndex) =>
        observationFeature (z.1 j) (z.2 j) * controlValue f (z.2 j)) := by
      have h₁ : Measurable (fun z : (Fin n → ℝ × ℝ) × (Fin n → FeatureIndex) => z.1 j) :=
        (measurable_pi_apply j).comp measurable_fst
      have h₂ : Measurable (fun z : (Fin n → ℝ × ℝ) × (Fin n → FeatureIndex) => z.2 j) :=
        (measurable_pi_apply j).comp measurable_snd
      exact (measurable_observationFeature.comp (h₁.prodMk h₂)).mul
        ((controlValue_continuous f).measurable.comp h₂)
    exact (hw.comp measurable_fst).mul (Finset.measurable_prod _ fun j _ => hfactor j)
  have hsplit (ξ : Fin n → ℝ × ℝ) (e : Fin n → FeatureIndex) :
      F (ξ, e) = (w ξ * ∏ j : Fin n, observationFeature (ξ j) (e j)) * c e := by
    simp only [F, c, Finset.prod_mul_distrib, mul_assoc]
  have hcol (e : Fin n → FeatureIndex) :
      (∫ ξ, F (ξ, e) ∂μ) = orderedFeatureKernel n R e * c e := by
    simp_rw [hsplit, integral_mul_const]
    rfl
  have hF₀ (z : (Fin n → ℝ × ℝ) × (Fin n → FeatureIndex)) : 0 ≤ F z :=
    mul_nonneg (orderedWaveKernel_nonneg hR _ _) (Finset.prod_nonneg fun _ _ =>
      mul_nonneg (observationFeature_nonnegative _ _) (controlValue_nonnegative _ _))
  have hi : Integrable F (μ.prod ν) := by
    apply (integrable_prod_iff' hmf.aestronglyMeasurable).2
    constructor
    · exact Filter.Eventually.of_forall fun e => by
        simp_rw [hsplit]
        exact (orderedFeatureKernel_integrable n hR e).mul_const _
    · simpa only [Real.norm_of_nonneg (hF₀ _), hcol] using hL2
  have hrow (ξ : Fin n → ℝ × ℝ) :
      (∫ e, F (ξ, e) ∂ν) =
        w ξ * ∏ j : Fin n, extendUnitPotential (unitFeaturePotential α β f) (ξ j) := by
    change (∫ e, w ξ * ∏ j : Fin n, (observationFeature (ξ j) (e j) * controlValue f (e j)) ∂ν) = _
    rw [integral_const_mul]
    by_cases hξ : w ξ = 0
    · simp [hξ]
    · congr 1
      change (∫ e : Fin n → FeatureIndex,
          ∏ j : Fin n, (observationFeature (ξ j) (e j) * controlValue f (e j)) ∂Measure.pi
            (fun _ : Fin n => featureMeasure α β)) = _
      rw [integral_fin_nat_prod_eq_prod (μ := fun _ : Fin n => featureMeasure α β)
        (fun j e => observationFeature (ξ j) e * controlValue f e)]
      apply Finset.prod_congr rfl
      intro j _
      have ht := orderedWaveKernel_endpoint_mem_Icc ξ hξ j
      simp only [extendUnitPotential, dite_eq_left ht, unitFeaturePotential, featurePotential,
        observationFeature_of_nonneg (ξ j) ht.1]
  change @inner ℝ _ _ k g = _
  rw [L2.inner_def]
  simp only [RCLike.inner_apply, conj_trivial]
  calc
    _ = ∫ e, orderedFeatureKernel n R e * c e ∂ν := integral_congr_ae hae
    _ = ∫ e, ∫ ξ, F (ξ, e) ∂μ ∂ν := by simp_rw [hcol]
    _ = ∫ ξ, ∫ e, F (ξ, e) ∂ν ∂μ := by
      rw [← integral_prod_symm F hi, integral_prod F hi]
    _ = _ := by
      simp_rw [hrow]
      exact unit_endpoint_integral_restrict _

private theorem featurePowerTensor_smul (n : ℕ) (c : ℝ) (h : FeatureSpace α β) :
    featurePowerTensor α β n (c • h) = c ^ n • featurePowerTensor α β n h := by
  let T := featurePowerTensor α β n h
  have hch : (c • h : FeatureSpace α β) =ᵐ[featureMeasure α β]
      (fun e : FeatureIndex => c * h e) := Lp.coeFn_smul c h
  apply Lp.ext
  filter_upwards [featurePowerTensor_ae (n := n) hch,
    featurePowerTensor_ae (h := h) (n := n) Filter.EventuallyEq.rfl,
    Lp.coeFn_smul (c ^ n) T] with e h₁ h₂ h₃
  change featurePowerTensor α β n (c • h) e = (c ^ n • T : FeatureTensor α β n) e
  rw [h₁, h₃]
  simp only [Pi.smul_apply, smul_eq_mul, show T e = _ from h₂, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Each paired chaos degree has the exact R^(2n) Duhamel coefficient
when the Wick control has scale sqrt(R(p−1)). -/
theorem WaveMomentModel.controlPairing_degree (M : WaveMomentModel α β Ω P)
    {hα : 0 < α} {hα₁ : α < 1} {hβ : 0 < β} {hβ₁ : β < 1}
    (hW : M.WienerIsometry) {R p : ℝ} (hR : 0 < R) (hp : 2 ≤ p)
    (n : ℕ) (f : PositiveControl) :
    @inner ℝ _ _
      ((R ^ (3 * (n : ℝ) / 2) * (p - 1) ^ (-(n : ℝ) / 2)) •
        M.wienerIntegral n (orderedFeatureTensor hα hα₁ hβ hβ₁ hR n))
      (((n.factorial : ℝ)⁻¹) • M.wienerIntegral n
        (featurePowerTensor α β n (Real.sqrt (R * (p - 1)) • controlToLp α β f))) =
      R ^ (2 * n) * deterministicWaveCoefficient R (unitFeaturePotential α β f) n ⟨1, by simp⟩ 0 := by
  let c := Real.sqrt (R * (p - 1))
  let g := featurePowerTensor α β n (c • controlToLp α β f)
  let k := orderedFeatureTensor hα hα₁ hβ hβ₁ hR n
  have hg := featurePowerTensor_mem_symmetric n (c • controlToLp α β f)
  have hfactor : (n.factorial : ℝ) ≠ 0 := by positivity
  have hp' : 0 < p - 1 := by linarith
  have hscale : (R ^ (3 * (n : ℝ) / 2) * (p - 1) ^ (-(n : ℝ) / 2)) * c ^ n =
      R ^ (2 * n) := by
    unfold c
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ n, ← Real.rpow_mul (mul_nonneg hR.le hp'.le)]
    have he : (1 / 2 : ℝ) * ↑n = (n : ℝ) / 2 := by ring
    rw [he, Real.mul_rpow hR.le hp'.le, mul_mul_mul_comm, ← Real.rpow_add hR,
      ← Real.rpow_add hp']
    have er : 3 * (n : ℝ) / 2 + (n : ℝ) / 2 = ((2 * n : ℕ) : ℝ) := by push_cast; ring
    have ep : -(n : ℝ) / 2 + (n : ℝ) / 2 = 0 := by ring
    rw [er, ep, Real.rpow_zero, mul_one, Real.rpow_natCast]
  change @inner ℝ _ _
    ((R ^ (3 * (n : ℝ) / 2) * (p - 1) ^ (-(n : ℝ) / 2)) • M.wienerIntegral n k)
    (((n.factorial : ℝ)⁻¹) • M.wienerIntegral n g) = _
  rw [real_inner_smul_left, real_inner_smul_right, WaveMomentModel.wienerIntegral,
    WaveMomentModel.wienerIntegral, hW.2, symmetrizeFeatureTensor_of_mem α β g hg,
    inner_symmetrizeFeatureTensor k g hg]
  change _ * (_ * (_ * @inner ℝ _ _ k (featurePowerTensor α β n (c • controlToLp α β f)))) = _
  rw [featurePowerTensor_smul, real_inner_smul_right,
    orderedFeatureTensor_control_inner hα hα₁ hβ hβ₁ hR n f,
    ← mul_assoc ((n.factorial : ℝ)⁻¹), inv_mul_cancel₀ hfactor, one_mul,
    ← mul_assoc, hscale]

private theorem tendsto_inner_degree_sum {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {a b : ℕ → H} {U Z c : H}
    (ha : HasSum a (U - c)) (hb : HasSum b (Z - c))
    (hc₁ : ∀ k, @inner ℝ _ _ (a k) c = 0) (hc₂ : ∀ k, @inner ℝ _ _ c (b k) = 0)
    (hzero : ∀ i j, i ≠ j → @inner ℝ _ _ (a i) (b j) = 0) :
    Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, @inner ℝ _ _ (a k) (b k))
      atTop (𝓝 (@inner ℝ _ _ U Z - @inner ℝ _ _ c c)) := by
  have hfinite (N : ℕ) :
      @inner ℝ _ _ (c + ∑ i ∈ Finset.range N, a i) (c + ∑ j ∈ Finset.range N, b j) =
        @inner ℝ _ _ c c + ∑ k ∈ Finset.range N, @inner ℝ _ _ (a k) (b k) := by
    rw [inner_add_left, inner_add_right c, inner_add_right (∑ i ∈ Finset.range N, a i)]
    simp only [inner_sum, sum_inner, hc₁, hc₂, Finset.sum_const_zero, add_zero, zero_add]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    exact Finset.sum_eq_single_of_mem i hi fun j _ hj => hzero j i hj
  have hU : Tendsto (fun N => c + ∑ i ∈ Finset.range N, a i) atTop (𝓝 U) := by
    simpa only [add_sub_cancel] using (tendsto_const_nhds (x := c)).add ha.tendsto_sum_nat
  have hZ : Tendsto (fun N => c + ∑ j ∈ Finset.range N, b j) atTop (𝓝 Z) := by
    simpa only [add_sub_cancel] using (tendsto_const_nhds (x := c)).add hb.tendsto_sum_nat
  have he := (hU.inner (𝕜 := ℝ) hZ).sub_const (@inner ℝ _ _ c c)
  convert he using 1
  funext N
  rw [hfinite, add_sub_cancel_left]

/-- The stochastic signed pairing equals the deterministic wave endpoint
at unit time and space zero for every original positive control. -/
theorem WaveMomentModel.controlPairing_eq_deterministicWaveEndpoint (M : WaveMomentModel α β Ω P)
    {hα : 0 < α} {hα₁ : α < 1} {hβ : 0 < β} {hβ₁ : β < 1}
    (hChaos : M.AttenuatedChaosExpansion hα hα₁ hβ hβ₁)
    (hG : M.IsonormalLaws) (hW : M.WienerIsometry) (hWick : M.WickExpansion hG)
    {R p : ℝ} (hR : 0 < R) (hp : 2 ≤ p) (f : PositiveControl) :
    let U := M.endpoint (attenuatedCovariance α β p) R
    let h := Real.sqrt (R * (p - 1)) • controlToLp α β f
    (∫ ω, U ω * (M.wickExponential hG h) ω ∂P) =
      deterministicWaveEndpoint R (unitFeaturePotential α β f) ⟨1, by simp⟩ 0 := by
  let _ := M.probability
  let U := M.endpoint (attenuatedCovariance α β p) R
  let h := Real.sqrt (R * (p - 1)) • controlToLp α β f
  let Z := M.wickExponential hG h
  let c := Lp.const 2 P (1 : ℝ)
  let a (k : ℕ) :=
    (R ^ (3 * ((k + 1 : ℕ) : ℝ) / 2) * (p - 1) ^ (-((k + 1 : ℕ) : ℝ) / 2)) •
      M.wienerIntegral (k + 1) (orderedFeatureTensor hα hα₁ hβ hβ₁ hR (k + 1))
  let b (k : ℕ) := ((k+1).factorial : ℝ)⁻¹ •
    M.wienerIntegral (k+1) (featurePowerTensor α β (k+1) h)
  obtain ⟨hU, ha⟩ := hChaos R p hR hp
  have ha' : HasSum a (hU.toLp U - c) := ha
  have hb : HasSum b (Z - c) := hWick h
  obtain ⟨f₀, hf₀⟩ := M.degreeZero_eq_const
  have hc₁ (k : ℕ) : @inner ℝ _ _ (a k) c = 0 := by
    unfold a WaveMomentModel.wienerIntegral
    rw [real_inner_smul_left, show c = M.symmetricWienerIntegral 0 f₀ from hf₀.symm,
      hW.1 (k+1) 0 (by omega), mul_zero]
  have hc₂ (k : ℕ) : @inner ℝ _ _ c (b k) = 0 := by
    unfold b WaveMomentModel.wienerIntegral
    rw [real_inner_smul_right, show c = M.symmetricWienerIntegral 0 f₀ from hf₀.symm,
      hW.1 0 (k+1) (by omega), mul_zero]
  have hzero (i j : ℕ) (hij : i ≠ j) : @inner ℝ _ _ (a i) (b j) = 0 := by
    unfold a b WaveMomentModel.wienerIntegral
    rw [real_inner_smul_left, real_inner_smul_right, hW.1 (i+1) (j+1) (by omega), mul_zero, mul_zero]
  have hn : @inner ℝ _ _ c c = 1 := by
    rw [real_inner_self_eq_norm_sq]
    dsimp [c]
    rw [Lp.norm_const' (p := 2) (μ := P) (c := (1 : ℝ)) (by norm_num) (by norm_num)]
    simp [Measure.real]
  let d (k : ℕ) := R ^ (2 * (k+1)) *
    deterministicWaveCoefficient R (unitFeaturePotential α β f) (k+1) finalUnitTime 0
  have he (k : ℕ) : @inner ℝ _ _ (a k) (b k) = d k := M.controlPairing_degree hW hR hp (k+1) f
  have hd (k : ℕ) : 0 ≤ d k := by
    apply mul_nonneg (pow_nonneg hR.le _)
    apply integral_nonneg
    intro ξ
    apply mul_nonneg (orderedWaveKernel_nonneg hR _ _)
    apply Finset.prod_nonneg
    intro j _
    unfold extendUnitPotential
    split
    · exact featurePotential_nonneg α β f _
    · exact le_rfl
  have hlim := tendsto_inner_degree_sum ha' hb hc₁ hc₂ hzero
  simp_rw [he, hn] at hlim
  have hs := (hasSum_iff_tendsto_nat_of_nonneg hd _).2 hlim
  have hpair : (∫ ω, U ω * Z ω ∂P) = @inner ℝ _ _ (hU.toLp U) Z := by
    rw [L2.inner_def]
    simp only [RCLike.inner_apply, conj_trivial]
    apply integral_congr_ae
    filter_upwards [hU.coeFn_toLp] with ω hω
    rw [hω, mul_comm]
  change (∫ ω, U ω * Z ω ∂P) =
    deterministicWaveEndpoint R (unitFeaturePotential α β f) finalUnitTime 0
  unfold deterministicWaveEndpoint
  change _ = 1 + ∑' k : ℕ, d k
  rw [hpair, hs.tsum_eq]
  ring

/-- The actual controlwise norm lower bound in the proof of Theorem 7.2.
The Wick scale cancels the dependence of the exponential cost on p. -/
theorem WaveMomentModel.attenuatedEndpoint_controlLower (M : WaveMomentModel α β Ω P)
    {hα : 0 < α} {hα₁ : α < 1} {hβ : 0 < β} {hβ₁ : β < 1}
    (hLaw : M.RescalingLaw) (hCompare : M.ExtendedMomentComparison)
    (hChaos : M.AttenuatedChaosExpansion hα hα₁ hβ hβ₁)
    (hG : M.IsonormalLaws) (hW : M.WienerIsometry) (hWick : M.WickExpansion hG)
    {R p : ℝ} (hR : 0 < R) (hp : 2 ≤ p) (f : PositiveControl) :
    deterministicWaveEndpoint R (unitFeaturePotential α β f) ⟨1, by simp⟩ 0 *
      Real.exp (-(R * ‖controlToLp α β f‖ ^ 2 / 2)) ≤
        lpNorm (M.endpoint (attenuatedCovariance α β p) R) (ENNReal.ofReal p) P := by
  let h := Real.sqrt (R * (p - 1)) • controlToLp α β f
  have hp₁ : 0 < p - 1 := by linarith
  have hcost : ‖h‖ ^ 2 / (2 * (p - 1)) = R * ‖controlToLp α β f‖ ^ 2 / 2 := by
    dsimp [h]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (mul_nonneg hR.le hp₁.le)]
    field_simp [hp₁.ne']
  have hlower := (M.attenuatedEndpoint_gaussianHolder hLaw hCompare hChaos hG hR hp h).2
  have he := M.controlPairing_eq_deterministicWaveEndpoint hChaos hG hW hWick hR hp f
  change (∫ ω, M.endpoint (attenuatedCovariance α β p) R ω * (M.wickExponential hG h) ω ∂P) =
    deterministicWaveEndpoint R (unitFeaturePotential α β f) finalUnitTime 0 at he
  simpa only [he, hcost, finalUnitTime] using hlower

/-- The normalized logarithmic lower bound keeps the same control-dependent
right-hand side for every real order p ≥ 2. -/
theorem WaveMomentModel.attenuatedEndpoint_logControlLower (M : WaveMomentModel α β Ω P)
    {hα : 0 < α} {hα₁ : α < 1} {hβ : 0 < β} {hβ₁ : β < 1}
    (hLaw : M.RescalingLaw) (hCompare : M.ExtendedMomentComparison)
    (hChaos : M.AttenuatedChaosExpansion hα hα₁ hβ hβ₁)
    (hG : M.IsonormalLaws) (hW : M.WienerIsometry) (hWick : M.WickExpansion hG)
    {R p : ℝ} (hR : 0 < R) (hp : 2 ≤ p) (f : PositiveControl) :
    Real.log (deterministicWaveEndpoint R (unitFeaturePotential α β f) ⟨1, by simp⟩ 0) / R -
      ‖controlToLp α β f‖ ^ 2 / 2 ≤
        Real.log (lpNorm (M.endpoint (attenuatedCovariance α β p) R) (ENNReal.ofReal p) P) / R := by
  let v := deterministicWaveEndpoint R (unitFeaturePotential α β f) finalUnitTime 0
  let cost := ‖controlToLp α β f‖ ^ 2 / 2
  have hv : 0 < v := zero_lt_one.trans_le (deterministicWaveEndpoint_one_le hR _ _ _
    (fun t x => featurePotential_nonneg α β f (⟨t.val, t.property.1⟩, x)))
  have hm : v * Real.exp (-(R * cost)) ≤
      lpNorm (M.endpoint (attenuatedCovariance α β p) R) (ENNReal.ofReal p) P := by
    simpa only [v, cost, finalUnitTime, mul_div_assoc] using M.attenuatedEndpoint_controlLower
      hLaw hCompare hChaos hG hW hWick hR hp f
  have hl := Real.log_le_log (mul_pos hv (Real.exp_pos _)) hm
  rw [Real.log_mul hv.ne' (Real.exp_pos _).ne', Real.log_exp] at hl
  have hnormalized := div_le_div_of_nonneg_right hl hR.le
  change Real.log v / R - cost ≤ _
  convert hnormalized using 1
  field_simp [hR.ne']
  ring

end SWEColored
