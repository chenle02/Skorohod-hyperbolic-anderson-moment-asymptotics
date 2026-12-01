module

public import SWEExactMomentsR6.FeatureTensor
public import SWEExactMomentsR6.ColoredCovariance
public import SWEExactMomentsR6.PhysicalThreshold
public import SWEExactMomentsR6.GaussianTilt
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

@[expose] public section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace SWEColored

/-- Measurable random variables and Wiener operators on one probability
space. Covariance is an index of the rescaled endpoint, so equality of
covariance functions identifies the corresponding endpoints. -/
structure WaveMomentModel (α β : ℝ) (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) where
  probability : IsProbabilityMeasure P
  u : ℝ → ℝ → ℝ → Ω → ℝ
  u_measurable : ∀ θ t x, Measurable (u θ t x)
  endpoint : (ℝ × ℝ → ℝ≥0∞) → ℝ → Ω → ℝ
  endpoint_measurable : ∀ Q R, Measurable (endpoint Q R)
  B : FeatureSpace α β →ₗᵢ[ℝ] Lp ℝ 2 P
  multipleIntegral : ∀ n : ℕ, SymmetricFeatureTensor α β (n+2) →L[ℝ] Lp ℝ 2 P

variable {α β : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The physical moment norm is derived from u at the requested real order. -/
noncomputable def WaveMomentModel.momentNorm (M : WaveMomentModel α β Ω P) (θ p t x : ℝ) :=
  lpNorm (M.u θ t x) (ENNReal.ofReal p) P

/-- The attenuated covariance for the p-normalized rescaled endpoint. -/
noncomputable def attenuatedCovariance (α β p : ℝ) (z : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((p - 1)⁻¹) * coloredCovariance α β z

theorem attenuatedCovariance_two (α β : ℝ) : attenuatedCovariance α β 2 = coloredCovariance α β := by
  funext z
  norm_num [attenuatedCovariance]

/-- Lemma 3.1 supplies equality of the physical and rescaled laws. -/
def WaveMomentModel.RescalingLaw (M : WaveMomentModel α β Ω P) : Prop :=
  ∀ θ p t x : ℝ, 0 < θ → 2 ≤ p → 0 < t →
    Measure.map (M.u θ t x) P =
      Measure.map (M.endpoint (attenuatedCovariance α β p)
        (SWER6Limits.physicalRadius θ (3 - α) (4 - α - β) t p)) P

/-- Lê's comparison, with extended norms before any integrability deduction. -/
def WaveMomentModel.ExtendedMomentComparison (M : WaveMomentModel α β Ω P) : Prop :=
  ∀ θ p t x : ℝ, 0 < θ → 2 ≤ p → 0 < t →
    eLpNorm (M.u θ t x) (ENNReal.ofReal p) P ≤
      eLpNorm (M.u ((p - 1) * θ) t x) 2 P

/-- Equality of laws transfers any extended norm, without assuming finiteness. -/
theorem WaveMomentModel.eLpNorm_rescaling (M : WaveMomentModel α β Ω P)
    (hLaw : M.RescalingLaw) {θ p t : ℝ} (x : ℝ)
    (hθ : 0 < θ) (hp : 2 ≤ p) (ht : 0 < t) (q : ℝ≥0∞) :
    eLpNorm (M.u θ t x) q P =
      eLpNorm (M.endpoint (attenuatedCovariance α β p)
        (SWER6Limits.physicalRadius θ (3 - α) (4 - α - β) t p)) q P := by
  let U := M.endpoint (attenuatedCovariance α β p)
    (SWER6Limits.physicalRadius θ (3 - α) (4 - α - β) t p)
  calc
    _ = eLpNorm (id : ℝ → ℝ) q (Measure.map (M.u θ t x) P) :=
      (eLpNorm_map_measure measurable_id.aestronglyMeasurable (M.u_measurable θ t x).aemeasurable).symm
    _ = eLpNorm (id : ℝ → ℝ) q (Measure.map U P) := by rw [hLaw θ p t x hθ hp ht]
    _ = _ := eLpNorm_map_measure measurable_id.aestronglyMeasurable (M.endpoint_measurable _ _).aemeasurable

/-- The jointly centered Gaussian law is expressed by the laws of every
finite real linear combination. Its variance uses the same feature norm. -/
def WaveMomentModel.IsonormalLaws (M : WaveMomentModel α β Ω P) : Prop :=
  ∀ (k : ℕ) (h : Fin k → FeatureSpace α β) (c : Fin k → ℝ),
    HasLaw (fun ω => ∑ j : Fin k, c j * (M.B (h j)) ω)
      (gaussianReal 0 (‖∑ j : Fin k, c j • h j‖₊ ^ 2)) P

/-- Marginal Gaussian laws follow by taking a one-coordinate combination. -/
theorem WaveMomentModel.hasLaw_B (M : WaveMomentModel α β Ω P)
    (hG : M.IsonormalLaws) (h : FeatureSpace α β) :
    HasLaw (M.B h : Ω → ℝ) (gaussianReal 0 (‖h‖₊ ^ 2)) P := by
  simpa only [Fin.sum_univ_one, one_mul, one_smul] using hG 1 (fun _ => h) (fun _ => 1)

/-- Covariance of B is the inner product of the actual feature space. -/
theorem WaveMomentModel.B_inner (M : WaveMomentModel α β Ω P) (f g : FeatureSpace α β) :
    (∫ ω, (M.B f) ω * (M.B g) ω ∂P) = @inner ℝ _ _ f g := by
  have h := M.B.inner_map_map f g
  rw [L2.inner_def] at h
  change (∫ ω, (M.B g) ω * (M.B f) ω ∂P) = @inner ℝ _ _ f g at h
  simpa only [mul_comm] using h

/-- The one-fold feature product and the single-feature measure agree under
evaluation at the only coordinate. -/
theorem measurePreserving_featureTensorOne (α β : ℝ) :
    MeasurePreserving (MeasurableEquiv.piUnique (fun _ : Fin 1 => FeatureIndex))
      (featureTensorMeasure α β 1) (featureMeasure α β) :=
  measurePreserving_piUnique (fun _ : Fin 1 => featureMeasure α β)

/-- Identify a single feature control with its one-fold symmetric tensor. -/
noncomputable def featureTensorOne (α β : ℝ) (h : FeatureSpace α β) :
    SymmetricFeatureTensor α β 1 := by
  let e := MeasurableEquiv.piUnique (fun _ : Fin 1 => FeatureIndex)
  let he := measurePreserving_featureTensorOne α β
  refine ⟨Lp.compMeasurePreserving e he h, ?_⟩
  rw [mem_symmetricFeatureTensor]
  intro σ
  have hσ : σ = 1 := Equiv.ext fun _ => Subsingleton.elim _ _
  subst σ
  exact Lp.compMeasurePreserving_id_apply _

/-- Read a one-coordinate tensor as a control on the single-feature space. -/
noncomputable def featureTensorOneToControl (α β : ℝ)
    (f : SymmetricFeatureTensor α β 1) : FeatureSpace α β :=
  let e := MeasurableEquiv.piUnique (fun _ : Fin 1 => FeatureIndex)
  Lp.compMeasurePreserving e.symm ((measurePreserving_featureTensorOne α β).symm e) f.val

theorem featureTensorOneToControl_featureTensorOne (α β : ℝ) (h : FeatureSpace α β) :
    featureTensorOneToControl α β (featureTensorOne α β h) = h := by
  let e := MeasurableEquiv.piUnique (fun _ : Fin 1 => FeatureIndex)
  let he := measurePreserving_featureTensorOne α β
  have hp : (e : (Fin 1 → FeatureIndex) → FeatureIndex) ∘ e.symm = id := by
    funext x
    exact e.apply_symm_apply x
  change Lp.compMeasurePreserving e.symm (he.symm e)
    (Lp.compMeasurePreserving e he h) = h
  rw [← Lp.compMeasurePreserving_comp_apply]
  revert ‹MeasurePreserving _ _ _›
  simp only [hp, Lp.compMeasurePreserving_id_apply, implies_true]

/-- Degree zero is the constant associated with the empty product.
Degree one is the isonormal process; higher degrees use the supplied maps. -/
noncomputable def WaveMomentModel.symmetricWienerIntegral (M : WaveMomentModel α β Ω P) :
    (n : ℕ) → SymmetricFeatureTensor α β n → Lp ℝ 2 P
  | 0, f => by
      letI := M.probability
      exact Lp.const 2 P (∫ e, (f.val : FeatureTensor α β 0) e ∂featureTensorMeasure α β 0)
  | 1, f => M.B (featureTensorOneToControl α β f)
  | n+2, f => M.multipleIntegral n f

/-- The Wiener integral of an arbitrary kernel uses its symmetrization. -/
noncomputable def WaveMomentModel.wienerIntegral (M : WaveMomentModel α β Ω P)
    (n : ℕ) (f : FeatureTensor α β n) : Lp ℝ 2 P :=
  M.symmetricWienerIntegral n (symmetrizeFeatureTensor α β f)

/-- The first multiple integral is B on the one-coordinate feature space. -/
theorem WaveMomentModel.firstIntegral_eq_B (M : WaveMomentModel α β Ω P)
    (h : FeatureSpace α β) :
    M.symmetricWienerIntegral 1 (featureTensorOne α β h) = M.B h := by
  simp only [symmetricWienerIntegral, featureTensorOneToControl_featureTensorOne]

/-- The Wiener-isometry premise on symmetric kernels.
The different-degree inner product is zero. In the same degree it is
the kernel inner product multiplied by n!. -/
def WaveMomentModel.WienerIsometry (M : WaveMomentModel α β Ω P) : Prop :=
  (∀ (n m : ℕ) (_hnm : n ≠ m) (f : SymmetricFeatureTensor α β n)
      (g : SymmetricFeatureTensor α β m),
    @inner ℝ _ _ (M.symmetricWienerIntegral n f) (M.symmetricWienerIntegral m g) = 0) ∧
  (∀ (n : ℕ) (f g : SymmetricFeatureTensor α β n),
    @inner ℝ _ _ (M.symmetricWienerIntegral n f) (M.symmetricWienerIntegral n g) =
      (n.factorial : ℝ) * @inner ℝ _ _ (f.val : FeatureTensor α β n) g.val)

/-- This is the right side of (7.2) as the definition of the W integral
after applying the supplied feature tensor isometry T^⊗n. -/
noncomputable def WaveMomentModel.transportedWienerIntegral (M : WaveMomentModel α β Ω P)
    (n : ℕ) {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Tn : H →ₗᵢ[ℝ] FeatureTensor α β n) (f : H) : Lp ℝ 2 P :=
  M.wienerIntegral n (Tn f)

/-- The pointwise pure tensor of a feature control is square integrable
for the product feature measure. -/
theorem featurePower_memLp (α β : ℝ) (n : ℕ) (h : FeatureSpace α β) :
    MemLp (fun e : Fin n → FeatureIndex => ∏ i : Fin n, h (e i)) 2
      (featureTensorMeasure α β n) := by
  have := featureMeasure_sigmaFinite α β
  have hm : Measurable (fun e : Fin n → FeatureIndex => ∏ i : Fin n, h (e i)) :=
    Finset.measurable_prod _ fun i _ => (Lp.stronglyMeasurable h).measurable.comp (measurable_pi_apply i)
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2
  simp_rw [← Finset.prod_pow]
  exact Integrable.fin_nat_prod fun _ => (Lp.memLp h).integrable_sq

/-- The L² class of the pure tensor h^⊗n. -/
noncomputable def featurePowerTensor (α β : ℝ) (n : ℕ) (h : FeatureSpace α β) :
    FeatureTensor α β n :=
  (featurePower_memLp α β n h).toLp (fun e => ∏ i : Fin n, h (e i))

/-- The normalized Wick exponential, represented in the model's real L² space. -/
noncomputable def WaveMomentModel.wickExponential (M : WaveMomentModel α β Ω P)
    (hG : M.IsonormalLaws) (h : FeatureSpace α β) : Lp ℝ 2 P := by
  have hm := SWEGaussianTilt.tilt_memLp (M.hasLaw_B hG h) (q := 2) (by norm_num)
  have h2 : MemLp (SWEGaussianTilt.tilt (M.B h : Ω → ℝ) (‖h‖₊ ^ 2)) 2 P := by
    simpa using hm
  exact h2.toLp _

/-- The Wick expansion premise (7.1) as an L² sum, with the constant one
split off and the actual pure feature tensors. -/
def WaveMomentModel.WickExpansion (M : WaveMomentModel α β Ω P) (hG : M.IsonormalLaws) : Prop :=
  letI := M.probability
  ∀ h : FeatureSpace α β, HasSum
    (fun n : ℕ => ((n+1).factorial : ℝ)⁻¹ •
      M.wienerIntegral (n+1) (featurePowerTensor α β (n+1) h))
    (M.wickExponential hG h - Lp.const 2 P 1)

end SWEColored
