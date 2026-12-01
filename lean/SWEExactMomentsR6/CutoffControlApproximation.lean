module

public import SWEExactMomentsR6.CutoffPotentialRegularity
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Tactic

@[expose] public section
set_option autoImplicit false

open MeasureTheory Set Filter Metric Topology
open scoped ContDiff ENNReal Topology

namespace SWEColored

private def featureEmbed : FeatureIndex → FeatureCoordinates :=
  Prod.map (Prod.map Subtype.val id) (Prod.map Subtype.val id)

private theorem isOpenEmbedding_featureEmbed : IsOpenEmbedding featureEmbed := by
  have ha := isOpen_Ioi.isOpenEmbedding_subtypeVal (s := Ioi (0 : ℝ))
  have h := ha.prodMap (IsOpenEmbedding.id (X := ℝ))
  exact h.prodMap h

private theorem range_featureEmbed : range featureEmbed = featureDomain := by
  ext z
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨⟨e.1.1.property, mem_univ _⟩, ⟨e.2.1.property, mem_univ _⟩⟩
  · rcases z with ⟨⟨a, y⟩, ⟨b, x⟩⟩
    intro hz
    exact ⟨((⟨a, hz.1.1⟩, y), (⟨b, hz.2.1⟩, x)), rfl⟩

private theorem continuous_featureExtend {f : FeatureIndex → ℝ}
    (hf : Continuous f) (hs : HasCompactSupport f) :
    Continuous (Function.extend featureEmbed f 0) := by
  have hE := isOpenEmbedding_featureEmbed
  apply continuous_of_tsupport
  intro z hz
  obtain ⟨e, _, rfl⟩ := hs.tsupport_extend_zero_subset hE.continuous hz
  rw [← hE.continuousAt_iff, Function.extend_comp hE.injective]
  exact hf.continuousAt

private def openAmbientBand (B : ℕ) : Set FeatureCoordinates :=
  (Ioo (1 / (B : ℝ)) (B : ℝ) ×ˢ univ) ×ˢ (Ioo (1 / (B : ℝ)) (B : ℝ) ×ˢ univ)

private theorem isOpen_openAmbientBand (B : ℕ) : IsOpen (openAmbientBand B) :=
  (isOpen_Ioo.prod isOpen_univ).prod (isOpen_Ioo.prod isOpen_univ)

private theorem openAmbientBand_subset_domain (B : ℕ) (hB : 0 < B) :
    openAmbientBand B ⊆ featureDomain := by
  have hB' : 0 < (B : ℝ) := by exact_mod_cast hB
  intro z hz
  exact ⟨⟨(one_div_pos.2 hB').trans hz.1.1.1, mem_univ _⟩,
    ⟨(one_div_pos.2 hB').trans hz.2.1.1, mem_univ _⟩⟩

private theorem featureEmbed_mem_openAmbientBand {B : ℕ} {e : FeatureIndex}
    (he : featureEmbed e ∈ openAmbientBand B) : e ∈ cutoffFeatureSet B :=
  ⟨⟨he.1.1.1.le, he.1.1.2.le⟩, ⟨he.2.1.1.le, he.2.1.2.le⟩⟩

private theorem cutoff_indicator_ae_zero {α β : ℝ} {N : ℕ} (f : CutoffFeatureSpace α β N) :
    ∀ᵐ e ∂featureMeasure α β, e ∉ cutoffFeatureSet N → cutoffControlExtend f e = 0 := by
  filter_upwards [cutoffControlExtend_coeFn f] with e he hout
  rw [he, indicator_of_notMem hout]

private theorem exists_continuous_positive_band_approx {α β : ℝ} {N : ℕ}
    (hN : 2 ≤ N) (f : PositiveCutoffControl α β N) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : FeatureIndex → ℝ, Continuous g ∧ HasCompactSupport g ∧
      (∀ e, 0 ≤ g e) ∧ tsupport g ⊆ cutoffFeatureSet (2*N) ∧
      ∃ hg : MemLp g 2 (featureMeasure α β), ‖cutoffControlExtend f.val - hg.toLp g‖ ≤ ε := by
  let μ := featureMeasure α β
  let u := cutoffControlExtend f.val
  have : LocallyCompactSpace (Ioi (0 : ℝ)) := isOpen_Ioi.locallyCompactSpace
  have : IsFiniteMeasureOnCompacts μ := featureMeasure_finiteOnCompacts α β
  obtain ⟨g, hgS, hgDist, hgC, _⟩ := (Lp.memLp u).exists_hasCompactSupport_eLpNorm_sub_le
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) ((ENNReal.ofReal_pos.mpr hε).ne')
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlt : (N : ℝ) < ((2*N : ℕ) : ℝ) := by push_cast; linarith
  have hs : Icc (1 / (N : ℝ)) (N : ℝ) ⊆ Ioo (1 / ((2*N : ℕ) : ℝ)) (((2*N : ℕ) : ℝ)) :=
    fun _ ha => ⟨(one_div_lt_one_div_of_lt hn hlt).trans_le ha.1, ha.2.trans_lt hlt⟩
  obtain ⟨ψ, hψ, hψrange, hψsupp, hψone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) isOpen_Ioo isClosed_Icc hs
  let mask (e : FeatureIndex) := ψ e.1.1 * ψ e.2.1
  have hr (a : ℝ) : ψ a ∈ Icc (0 : ℝ) 1 := hψrange (mem_range_self a)
  have hmaskC : Continuous mask := by
    exact (hψ.continuous.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).mul
      (hψ.continuous.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)))
  have hmask (e : FeatureIndex) : 0 ≤ mask e ∧ mask e ≤ 1 :=
    ⟨mul_nonneg (hr _).1 (hr _).1,
      mul_le_mul (hr _).2 (hr _).2 (hr _).1 zero_le_one |>.trans_eq (one_mul _)⟩
  have hm1 (e : FeatureIndex) (he : e ∈ cutoffFeatureSet N) : mask e = 1 := by
    simp only [mask, (hψone _).1 he.1, (hψone _).1 he.2, one_mul]
  have hmSupport : Function.support mask ⊆ cutoffFeatureSet (2*N) := by
    intro e he
    have hne : mask e ≠ 0 := he
    have h₁ : (e.1.1 : ℝ) ∈ Function.support ψ := fun hz => hne (by simp [mask, hz])
    have h₂ : (e.2.1 : ℝ) ∈ Function.support ψ := fun hz => hne (by simp [mask, hz])
    rw [hψsupp] at h₁ h₂
    exact ⟨⟨h₁.1.le, h₁.2.le⟩, ⟨h₂.1.le, h₂.2.le⟩⟩
  let v (e : FeatureIndex) := mask e * |g e|
  have hvC : Continuous v := hmaskC.mul hgC.abs
  have hvS : HasCompactSupport v := hgS.abs.mul_left
  have hv0 (e : FeatureIndex) : 0 ≤ v e := mul_nonneg (hmask e).1 (abs_nonneg _)
  have hclosed : IsClosed (cutoffFeatureSet (2*N)) := by
    exact (isClosed_Icc.preimage (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).inter
      (isClosed_Icc.preimage (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)))
  have hvs : tsupport v ⊆ cutoffFeatureSet (2*N) :=
    hclosed.closure_subset_iff.mpr (fun e he => hmSupport (fun hz => he (by simp [v, hz])))
  have hv := hvC.memLp_of_hasCompactSupport (p := 2) (μ := μ) hvS
  have hm : ∀ᵐ e ∂μ, ‖(u : FeatureIndex → ℝ) e - v e‖ ≤ ‖u e - g e‖ := by
    filter_upwards [cutoffControlExtend_nonneg f, cutoff_indicator_ae_zero f.val] with e hu hout
    change 0 ≤ u e at hu
    by_cases he : e ∈ cutoffFeatureSet N
    · have hv' : v e = |g e| := by simp [v, hm1 e he]
      simpa only [hv', Real.norm_eq_abs, abs_of_nonneg hu] using abs_abs_sub_abs_le_abs_sub (u e) (g e)
    · have he0 : u e = 0 := hout he
      rw [he0, zero_sub, zero_sub, norm_neg, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (hv0 e)]
      exact mul_le_of_le_one_left (abs_nonneg _) (hmask e).2
  have hnorm : eLpNorm ((u : FeatureIndex → ℝ) - v) 2 μ ≤ ENNReal.ofReal ε :=
    (eLpNorm_mono_ae ((Lp.memLp u).sub hv).aestronglyMeasurable hm).trans hgDist
  refine ⟨v, hvC, hvS, hv0, hvs, hv, ?_⟩
  have hdist : edist u (hv.toLp v) ≤ ENNReal.ofReal ε := by
    rw [Lp.edist_def, eLpNorm_congr_ae (EventuallyEq.rfl.sub hv.coeFn_toLp)]
    exact hnorm
  rw [← dist_eq_norm, Lp.dist_edist]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hdist).trans_eq (ENNReal.toReal_ofReal hε.le)

private theorem smooth_nonnegative_compact_approx {g : FeatureCoordinates → ℝ}
    {U : Set FeatureCoordinates} (hg : Continuous g) (hgS : HasCompactSupport g)
    (hg0 : ∀ z, 0 ≤ g z) (hU : IsOpen U) (hsub : tsupport g ⊆ U) :
    ∃ K : Set FeatureCoordinates, IsCompact K ∧ K ⊆ U ∧ tsupport g ⊆ K ∧
      ∀ η : ℝ, 0 < η → ∃ F : FeatureCoordinates → ℝ,
        ContDiff ℝ (∞ : ℕ∞ω) F ∧ (∀ z, 0 ≤ F z) ∧ tsupport F ⊆ K ∧
        ∀ z, |F z - g z| ≤ η := by
  obtain ⟨r, hr, hrU⟩ := hgS.exists_cthickening_subset_open hU hsub
  let T := tsupport g
  let K := cthickening r T
  have hK : IsCompact K := hgS.cthickening
  have hT : T ⊆ thickening r T := self_subset_thickening hr _
  obtain ⟨ψ, hψ, hψr, hψs, hψ1⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) isOpen_thickening isClosed_closure hT
  refine ⟨K, hK, hrU, hT.trans (thickening_subset_cthickening _ _), fun η hη => ?_⟩
  obtain ⟨h, hh, hdist⟩ := (hgS.uniformContinuous_of_continuous hg).exists_contDiff_dist_le (half_pos hη)
  let F (z : FeatureCoordinates) := ψ z * (h z + η / 2)
  have hψbounds (z : FeatureCoordinates) : ψ z ∈ Icc (0 : ℝ) 1 := hψr (mem_range_self z)
  have hF0 (z : FeatureCoordinates) : 0 ≤ F z := by
    have hclose := hdist z
    rw [Real.dist_eq, abs_lt] at hclose
    exact mul_nonneg (hψbounds z).1 (by linarith [hclose.1, hg0 z])
  have hFs : tsupport F ⊆ K := by
    apply isClosed_cthickening.closure_subset_iff.mpr
    intro z hz
    have hψz : ψ z ≠ 0 := fun hzero => hz (by simp [F, hzero])
    exact thickening_subset_cthickening _ _ (hψs ▸ hψz)
  refine ⟨F, hψ.mul (hh.add contDiff_const), hF0, hFs, fun z => ?_⟩
  have hψg : ψ z * g z = g z := by
    by_cases hz : z ∈ T
    · rw [(hψ1 z).1 hz, one_mul]
    · have hz0 : g z = 0 := Function.notMem_support.mp (fun hs => hz (subset_tsupport _ hs))
      simp [hz0]
  have hdiff : F z - g z = ψ z * (h z - g z + η / 2) := by
    unfold F
    rw [mul_add, mul_add, mul_sub, hψg]
    ring
  rw [hdiff, abs_mul, abs_of_nonneg (hψbounds z).1]
  calc
    _ ≤ |h z - g z + η / 2| := mul_le_of_le_one_left (abs_nonneg _) (hψbounds z).2
    _ ≤ |h z - g z| + |η / 2| := abs_add_le _ _
    _ ≤ η := by
      have hclose := hdist z
      rw [Real.dist_eq] at hclose
      rw [abs_of_pos (half_pos hη)]
      linarith

private theorem lpNorm_sub_le_of_supported_sup_bound {α β : ℝ}
    {g h : FeatureIndex → ℝ} (hg : MemLp g 2 (featureMeasure α β))
    (hh : MemLp h 2 (featureMeasure α β)) {K : Set FeatureIndex} (hK : IsCompact K)
    {η : ℝ} (hη : 0 ≤ η) (hbound : ∀ e, |g e - h e| ≤ η)
    (hzero : ∀ e, e ∉ K → g e = h e) :
    ‖hg.toLp g - hh.toLp h‖ ≤ η * ((featureMeasure α β K) ^ (1 / 2 : ℝ)).toReal := by
  let μ := featureMeasure α β
  have : IsFiniteMeasureOnCompacts μ := featureMeasure_finiteOnCompacts α β
  have hη' : ‖η‖ₑ = ENNReal.ofReal η := by
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg hη]
  have hμfin : μ K ^ (1 / 2 : ℝ) < ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg (by norm_num) hK.measure_lt_top.ne
  have hnorm : eLpNorm (g - h) 2 μ ≤ eLpNorm (K.indicator fun _ : FeatureIndex => η) 2 μ := by
    refine eLpNorm_mono (hg.sub hh).aestronglyMeasurable (fun e => ?_)
    by_cases he : e ∈ K
    · rw [Pi.sub_apply, indicator_of_mem he, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hη]
      exact hbound e
    · simp [he, hzero e he]
  rw [eLpNorm_indicator_const hK.measurableSet.nullMeasurableSet (by norm_num) (by norm_num),
    ENNReal.toReal_ofNat, hη'] at hnorm
  have hdist : edist (hg.toLp g) (hh.toLp h) ≤ ENNReal.ofReal η * μ K ^ (1 / 2 : ℝ) := by
    rw [Lp.edist_def, eLpNorm_congr_ae (hg.coeFn_toLp.sub hh.coeFn_toLp)]
    exact hnorm
  rw [← dist_eq_norm, Lp.dist_edist]
  exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμfin.ne) hdist).trans_eq (by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hη])

/-- The zero extension of an actual nonnegative cutoff control can be
approximated in K by the original smooth controls. All approximants may be
kept in the same larger scale band. -/
theorem exists_smooth_cutoffControl_approx {α β : ℝ} {N : ℕ} (hN : 2 ≤ N)
    (f : PositiveCutoffControl α β N) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : PositiveControl, tsupport (controlValue g) ⊆ cutoffFeatureSet (4*N) ∧
      ‖cutoffControlExtend f.val - controlToLp α β g‖ ≤ ε := by
  let μ := featureMeasure α β
  obtain ⟨v, hvC, hvS, hv0, hvBand, hvLp, hvDist⟩ :=
    exists_continuous_positive_band_approx hN f (half_pos hε)
  let G := Function.extend featureEmbed v 0
  have hE := isOpenEmbedding_featureEmbed
  have hGC : Continuous G := continuous_featureExtend hvC hvS
  have hGS : HasCompactSupport G := hvS.extend_zero hE.continuous
  have hGE (e : FeatureIndex) : G (featureEmbed e) = v e :=
    Function.Injective.extend_apply hE.injective _ _ _
  have hG0 (z : FeatureCoordinates) : 0 ≤ G z := by
    by_cases hz : z ∈ range featureEmbed
    · rcases hz with ⟨e, rfl⟩
      exact (hGE e).symm ▸ hv0 e
    · change 0 ≤ Function.extend featureEmbed v 0 z
      rw [Function.extend_apply' _ _ _ hz]
      exact le_rfl
  have h2n : 0 < ((2*N : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2*N by omega)
  have hbig : ((2*N : ℕ) : ℝ) < ((4*N : ℕ) : ℝ) := by exact_mod_cast (show 2*N < 4*N by omega)
  have hGband : tsupport G ⊆ openAmbientBand (4*N) := by
    intro z hz
    obtain ⟨e, he, rfl⟩ := hvS.tsupport_extend_zero_subset hE.continuous hz
    have h := hvBand he
    have hl := one_div_lt_one_div_of_lt h2n hbig
    exact ⟨⟨⟨hl.trans_le h.1.1, h.1.2.trans_lt hbig⟩, mem_univ _⟩,
      ⟨⟨hl.trans_le h.2.1, h.2.2.trans_lt hbig⟩, mem_univ _⟩⟩
  obtain ⟨K', hK', hK'band, hGK, hsmooth⟩ :=
    smooth_nonnegative_compact_approx hGC hGS hG0 (isOpen_openAmbientBand _) hGband
  have hKd : K' ⊆ featureDomain :=
    hK'band.trans (openAmbientBand_subset_domain _ (by omega))
  let K := featureEmbed ⁻¹' K'
  have hK : IsCompact K := hE.isInducing.isCompact_preimage' hK' (by rwa [range_featureEmbed])
  let C := ((μ K) ^ (1 / 2 : ℝ)).toReal
  let η := ε / 2 / (C + 1)
  have hη : 0 < η := div_pos (half_pos hε) (by dsimp [C]; positivity)
  obtain ⟨F, hF, hF0, hFK, hdiff⟩ := hsmooth η hη
  let g : PositiveControl :=
    ⟨F, hF, hK'.of_isClosed_subset isClosed_closure hFK, hFK.trans hKd, fun z _ => hF0 z⟩
  have hval (e : FeatureIndex) : controlValue g e = F (featureEmbed e) := rfl
  have hgs : tsupport (controlValue g) ⊆ cutoffFeatureSet (4*N) := by
    have hs : tsupport (controlValue g) ⊆ K := hK.isClosed.closure_subset_iff.mpr (by
      intro e he
      exact hFK (subset_tsupport F (show F (featureEmbed e) ≠ 0 from he)))
    exact hs.trans (fun e he => featureEmbed_mem_openAmbientBand (hK'band he))
  have hd (e : FeatureIndex) : |v e - controlValue g e| ≤ η := by
    rw [hval, ← hGE e, abs_sub_comm]
    exact hdiff (featureEmbed e)
  have hzero (e : FeatureIndex) (he : e ∉ K) : v e = controlValue g e := by
    rw [hval, ← hGE e]
    have hGz : G (featureEmbed e) = 0 :=
      Function.notMem_support.mp fun hs => he (hGK (subset_tsupport _ hs))
    have hFz : F (featureEmbed e) = 0 :=
      Function.notMem_support.mp fun hs => he (hFK (subset_tsupport _ hs))
    rw [hGz, hFz]
  have hnorm : ‖hvLp.toLp v - controlToLp α β g‖ ≤ η * C :=
    lpNorm_sub_le_of_supported_sup_bound hvLp (controlValue_memLp α β g) hK hη.le hd hzero
  have hε₂ : η * C ≤ ε / 2 := by
    have hC : 0 ≤ C := ENNReal.toReal_nonneg
    calc
      _ ≤ η * (C + 1) := mul_le_mul_of_nonneg_left (by linarith) hη.le
      _ = _ := div_mul_cancel₀ _ (by positivity)
  refine ⟨g, hgs, ?_⟩
  have htri := dist_triangle (cutoffControlExtend f.val) (hvLp.toLp v) (controlToLp α β g)
  simp only [dist_eq_norm] at htri
  linarith [hnorm.trans hε₂]

end SWEColored
