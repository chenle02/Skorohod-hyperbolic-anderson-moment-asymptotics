module

public import SWEExactMomentsR5.FeatureSpace
public import SWEExactMomentsR5.GaussianFeature
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section
set_option autoImplicit false

open MeasureTheory Set Topology
open scoped ContDiff ENNReal NNReal

namespace SWEColored

/-- The real coordinates of a feature index before imposing positive scales. -/
abbrev FeatureCoordinates := (ℝ × ℝ) × (ℝ × ℝ)

/-- The open Euclidean coordinate domain of the feature space. -/
def featureDomain : Set FeatureCoordinates :=
  (Set.Ioi (0 : ℝ) ×ˢ Set.univ) ×ˢ (Set.Ioi (0 : ℝ) ×ˢ Set.univ)

/-- Nonnegative smooth controls on the open feature domain, stored as their
smooth zero extensions with compact support inside the domain. -/
def PositiveControl :=
  { f : FeatureCoordinates → ℝ //
      ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ featureDomain ∧
        ∀ e ∈ featureDomain, 0 ≤ f e }

/-- Evaluate the control at its positive-scale feature coordinates. -/
def controlValue (f : PositiveControl) (e : FeatureIndex) : ℝ :=
  f.val (((e.1.1 : ℝ), e.1.2), ((e.2.1 : ℝ), e.2.2))

/-- The product of the Gaussian features in time and space. -/
noncomputable def featureKernel (ξ : Set.Ici (0 : ℝ) × ℝ) (e : FeatureIndex) : ℝ :=
  SWER5.gaussianFeature (e.1.1 : ℝ) ((ξ.1 : ℝ) - e.1.2) *
    SWER5.gaussianFeature (e.2.1 : ℝ) (ξ.2 - e.2.2)

/-- The potential obtained by integrating a control against the feature. -/
noncomputable def featurePotential (α β : ℝ) (f : PositiveControl)
    (ξ : Set.Ici (0 : ℝ) × ℝ) : ℝ :=
  ∫ e, featureKernel ξ e * controlValue f e ∂featureMeasure α β

/-- The feature measure is finite on compact subsets of the positive-scale domain. -/
theorem featureMeasure_finiteOnCompacts (α β : ℝ) :
    IsFiniteMeasureOnCompacts (featureMeasure α β) := by
  let positiveVolume : Measure (Set.Ioi (0 : ℝ)) :=
    (volume : Measure ℝ).comap Subtype.val
  have : IsFiniteMeasureOnCompacts positiveVolume :=
    IsFiniteMeasureOnCompacts.comap' (volume : Measure ℝ) continuous_subtype_val
      (MeasurableEmbedding.subtype_coe measurableSet_Ioi)
  have : LocallyCompactSpace (Set.Ioi (0 : ℝ)) := isOpen_Ioi.locallyCompactSpace
  have : IsLocallyFiniteMeasure positiveVolume := inferInstance
  have : IsLocallyFiniteMeasure featureVolume := by
    change IsLocallyFiniteMeasure
      ((positiveVolume.prod (volume : Measure ℝ)).prod (positiveVolume.prod (volume : Measure ℝ)))
    infer_instance
  have hweight (ρ : ℝ) : Continuous (scaleWeight ρ) :=
    (continuous_subtype_val.rpow_const fun a => Or.inl a.property.ne').div_const _
  let weight (e : FeatureIndex) : ℝ≥0 :=
    Real.toNNReal (scaleWeight β e.1.1 * scaleWeight α e.2.1)
  have hweightNN : Continuous weight := continuous_real_toNNReal.comp
    (((hweight β).comp (continuous_fst.comp continuous_fst)).mul
      ((hweight α).comp (continuous_fst.comp continuous_snd)))
  refine ⟨fun S hS => ?_⟩
  rw [featureMeasure, withDensity_apply _ hS.isClosed.measurableSet]
  exact setLIntegral_lt_top_of_isCompact hS.measure_ne_top hS hweightNN

/-- Evaluation of a smooth control is continuous on the feature space. -/
theorem controlValue_continuous (f : PositiveControl) : Continuous (controlValue f) :=
  f.property.1.continuous.comp
    (((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
      (continuous_snd.comp continuous_fst)).prodMk
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).prodMk
        (continuous_snd.comp continuous_snd)))

/-- The support remains compact when the control is restricted to the feature space. -/
theorem controlValue_hasCompactSupport (f : PositiveControl) : HasCompactSupport (controlValue f) := by
  let embed : FeatureIndex → FeatureCoordinates :=
    Prod.map (Prod.map Subtype.val id) (Prod.map Subtype.val id)
  have hEmbed : IsEmbedding embed :=
    (IsEmbedding.subtypeVal.prodMap IsEmbedding.id).prodMap
      (IsEmbedding.subtypeVal.prodMap IsEmbedding.id)
  have hRange : featureDomain ⊆ Set.range embed := by
    rintro ⟨⟨a, y⟩, ⟨b, z⟩⟩ ⟨⟨ha, _⟩, ⟨hb, _⟩⟩
    exact ⟨((⟨a, ha⟩, y), (⟨b, hb⟩, z)), rfl⟩
  refine HasCompactSupport.of_support_subset_isCompact
    (hEmbed.isInducing.isCompact_preimage' f.property.2.1
      (f.property.2.2.1.trans hRange)) ?_
  intro e he
  exact subset_tsupport f.val he

/-- The Gaussian feature product is continuous in the positive feature coordinates. -/
theorem featureKernel_continuous (ξ : Set.Ici (0 : ℝ) × ℝ) :
    Continuous (featureKernel ξ) := by
  have hg (v : ℝ) :
      Continuous (fun q : Set.Ioi (0 : ℝ) × ℝ =>
        SWER5.gaussianFeature (q.1 : ℝ) (v - q.2)) := by
    have ha : Continuous (fun q : Set.Ioi (0 : ℝ) × ℝ => (q.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    unfold SWER5.gaussianFeature
    refine (((continuous_const.mul ha).div_const _).rpow_const (fun _ => Or.inr (by norm_num))).mul ?_
    exact Real.continuous_exp.comp
      ((continuous_const.mul ha).mul ((continuous_const.sub continuous_snd).pow 2))
  exact ((hg (ξ.1 : ℝ)).comp continuous_fst).mul ((hg ξ.2).comp continuous_snd)

/-- The compactly supported control makes the weighted potential integrand integrable. -/
theorem featurePotential_integrable (α β : ℝ) (f : PositiveControl)
    (ξ : Set.Ici (0 : ℝ) × ℝ) :
    Integrable (fun e => featureKernel ξ e * controlValue f e) (featureMeasure α β) := by
  have := featureMeasure_finiteOnCompacts α β
  exact ((featureKernel_continuous ξ).mul (controlValue_continuous f)).integrable_of_hasCompactSupport
    (controlValue_hasCompactSupport f).mul_left

/-- The potential of a nonnegative control is nonnegative. -/
theorem featurePotential_nonneg (α β : ℝ) (f : PositiveControl)
    (ξ : Set.Ici (0 : ℝ) × ℝ) : 0 ≤ featurePotential α β f ξ := by
  apply integral_nonneg
  intro e
  have hf : 0 ≤ controlValue f e :=
    f.property.2.2.2 _ ⟨⟨e.1.1.property, Set.mem_univ _⟩, ⟨e.2.1.property, Set.mem_univ _⟩⟩
  have hg (a : Set.Ioi (0 : ℝ)) (v : ℝ) : 0 ≤ SWER5.gaussianFeature (a : ℝ) v := by
    have ha : 0 < (a : ℝ) := a.property
    unfold SWER5.gaussianFeature
    positivity
  exact mul_nonneg (mul_nonneg (hg _ _) (hg _ _)) hf

/-- A smooth control with compact support inside the feature domain belongs to K. -/
theorem controlValue_memLp (α β : ℝ) (f : PositiveControl) :
    MemLp (controlValue f) 2 (featureMeasure α β) := by
  have := featureMeasure_finiteOnCompacts α β
  exact (controlValue_continuous f).memLp_of_hasCompactSupport (controlValue_hasCompactSupport f)

/-- The weighted L² class of a smooth control. -/
noncomputable def controlToLp (α β : ℝ) (f : PositiveControl) : FeatureSpace α β :=
  (controlValue_memLp α β f).toLp (controlValue f)

/-- The weighted L² class is represented almost everywhere by the control. -/
theorem controlToLp_ae (α β : ℝ) (f : PositiveControl) :
    (controlToLp α β f : FeatureIndex → ℝ) =ᵐ[featureMeasure α β] controlValue f :=
  (controlValue_memLp α β f).coeFn_toLp

/-- The squared cost norm is the integral of the square of the control. -/
theorem controlToLp_norm_sq (α β : ℝ) (f : PositiveControl) :
    ‖controlToLp α β f‖ ^ 2 = ∫ e, (controlValue f e) ^ 2 ∂featureMeasure α β := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  apply integral_congr_ae
  filter_upwards [controlToLp_ae α β f] with e he
  change (controlToLp α β f e) ^ 2 = (controlValue f e) ^ 2
  rw [he]

end SWEColored
