module

public import SWEExactMomentsR6.DeterministicWaveIntervalEigenfunction
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic

/-!
Unqualified numbered references are to the deterministic wave note, arXiv:2611.38873v1.
-/

@[expose] public section
set_option autoImplicit false

open MeasureTheory Set Filter SWER6Amplitude
open scoped Topology

namespace SWEColored

private theorem WavePotentialHypA.uniform_space_time_diff {B : ℝ} {w : ℝ → ℝ}
    {V : UnitTime → ℝ → ℝ} (hw : WaveTimeModulus w) (hV : WavePotentialHypA B w V)
    (s : UnitTime) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t : UnitTime, dist t s < δ → ∀ x, |V t x-V s x| ≤ ε := by
  have he : ∀ᶠ y in 𝓝[>] (0 : ℝ), w y < ε := hw.tendsto_zero.eventually (Iio_mem_nhds hε)
  rw [eventually_nhdsWithin_iff] at he
  obtain ⟨δ,hδ,hclose⟩ := Metric.eventually_nhds_iff.1 he
  refine ⟨δ,hδ,fun t ht x => (hV.modulus t s x).trans ?_⟩
  have ht' : |t.val-s.val| < δ := by
    change dist t.val s.val < δ at ht
    rwa [Real.dist_eq] at ht
  rcases eq_or_lt_of_le (abs_nonneg (t.val-s.val)) with hzero | hpos
  · rw [← hzero,hw.zero]
    exact hε.le
  · exact (hclose (by simpa only [Real.dist_eq,sub_zero,abs_abs] using ht') hpos).le

/-- The time modulus and continuity of the spatial sections imply
joint continuity of the unfrozen potential. -/
theorem WavePotentialHypA.continuous {B : ℝ} {w : ℝ → ℝ} {V : UnitTime → ℝ → ℝ}
    (hw : WaveTimeModulus w) (hV : WavePotentialHypA B w V) :
    Continuous (fun q : UnitTime × ℝ => V q.1 q.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  apply Metric.continuousAt_iff.2
  intro ε hε
  obtain ⟨a,ha,hTime⟩ := hV.uniform_space_time_diff hw p.1 (show 0 < ε/3 by positivity)
  obtain ⟨b,hb,hSpace⟩ := Metric.continuousAt_iff.mp
    ((hV.contDiffSpace p.1).continuous.continuousAt (x := p.2)) (ε/3) (by positivity)
  refine ⟨min a b,lt_min ha hb,fun q hq => ?_⟩
  rw [Prod.dist_eq] at hq
  have ht : dist q.1 p.1 < a :=
    (lt_of_le_of_lt (le_max_left _ _) hq).trans_le (min_le_left _ _)
  have hx : dist q.2 p.2 < b :=
    (lt_of_le_of_lt (le_max_right _ _) hq).trans_le (min_le_right _ _)
  have h1 := hTime q.1 ht q.2
  have h2 := hSpace hx
  simp only [Real.dist_eq] at h2 ⊢
  refine (abs_sub_le (V q.1 q.2) (V p.1 q.2) (V p.1 p.2)).trans_lt ?_
  linarith

/-- Clamp ambient time to the closed unit interval. -/
noncomputable def waveClampedTime (s : ℝ) : UnitTime :=
  ⟨max 0 (min 1 s),le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem continuous_waveClampedTime : Continuous waveClampedTime :=
  (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _

theorem waveClampedTime_val_of_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (waveClampedTime s).val = s := by
  simp only [waveClampedTime,min_eq_right hs.2,max_eq_right hs.1]

theorem waveClampedTime_coe (s : UnitTime) : waveClampedTime s.val = s :=
  Subtype.ext (waveClampedTime_val_of_mem s.property)

/-- The unfrozen source Vv, extended continuously in time by clamping. -/
noncomputable def unfrozenWaveSource (R : ℝ) (V : UnitTime → ℝ → ℝ) (s x : ℝ) : ℝ :=
  V (waveClampedTime s) x*deterministicWaveEndpoint R V (waveClampedTime s) x

theorem unfrozenWaveSource_coe (R : ℝ) (V : UnitTime → ℝ → ℝ) (s : UnitTime) (x : ℝ) :
    unfrozenWaveSource R V s.val x = V s x*deterministicWaveEndpoint R V s x := by
  rw [unfrozenWaveSource,waveClampedTime_coe]

private theorem WavePotentialHypA.endpoint_uniform_bound {B R : ℝ} {w : ℝ → ℝ}
    {V : UnitTime → ℝ → ℝ} (hV : WavePotentialHypA B w V) (hR : 0 < R) (hB : 0 ≤ B)
    (t : UnitTime) (x : ℝ) : |deterministicWaveEndpoint R V t x| ≤ Real.cosh (R*Real.sqrt B) := by
  have hVB (s : UnitTime) (y : ℝ) : |V s y| ≤ B := by
    rw [abs_of_nonneg (hV.nonneg s y)]
    exact hV.bounded s y
  rw [deterministicWaveEndpoint_eq_freeWaveSolution_one hR hB hV.measurable hVB]
  simpa only [one_mul,Real.norm_eq_abs] using
    freeWaveSolution_norm_le hR hB zero_le_one hV.measurable
      (F := fun _ _ => 1) measurable_const hVB (by norm_num) t x

theorem WavePotentialHypA.unfrozenSource_spec {B R : ℝ} {w : ℝ → ℝ}
    {V : UnitTime → ℝ → ℝ} (hw : WaveTimeModulus w) (hV : WavePotentialHypA B w V)
    (hR : 0 < R) (hB : 0 ≤ B) :
    Continuous (fun p : ℝ × ℝ => unfrozenWaveSource R V p.1 p.2) ∧
      ∀ s x, ‖unfrozenWaveSource R V s x‖ ≤ B*Real.cosh (R*Real.sqrt B) := by
  have hp : Continuous (fun p : ℝ × ℝ => (waveClampedTime p.1,p.2)) :=
    (continuous_waveClampedTime.comp continuous_fst).prodMk continuous_snd
  refine ⟨((hV.continuous hw).mul (hV.endpoint_continuous hR)).comp hp,?_⟩
  intro s x
  unfold unfrozenWaveSource
  rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (hV.nonneg _ _)]
  exact mul_le_mul (hV.bounded _ _) (hV.endpoint_uniform_bound hR hB _ _) (abs_nonneg _) hB

/-- The Duhamel representative with constant free term one. -/
noncomputable def unfrozenWaveAmbient (R : ℝ) (V : UnitTime → ℝ → ℝ) (t x : ℝ) : ℝ :=
  1+R/2*waveConeIntegral R (unfrozenWaveSource R V) t x

theorem unfrozenWaveAmbient_eq_endpoint {B R : ℝ} {w : ℝ → ℝ}
    {V : UnitTime → ℝ → ℝ} (hV : WavePotentialHypA B w V)
    (hR : 0 < R) (hB : 0 ≤ B) (t : UnitTime) (x : ℝ) :
    unfrozenWaveAmbient R V t.val x = deterministicWaveEndpoint R V t x := by
  let u := deterministicWaveEndpoint R V
  have hM : Measurable (fun q : UnitTime × ℝ => u q.1 q.2) := (hV.endpoint_continuous hR).measurable
  have hVB (s : UnitTime) (y : ℝ) : |V s y| ≤ B := by
    rw [abs_of_nonneg (hV.nonneg s y)]
    exact hV.bounded s y
  let H (s y : ℝ) := extendUnitPotential V (s,y)*extendUnitPotential u (s,y)
  have hD := waveDuhamelStep_eq_coneIntegral hR hB (Real.cosh_pos _).le hV.measurable
    hM hVB (hV.endpoint_uniform_bound hR hB) t x
  have hE (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (y : ℝ) :
      H s y = unfrozenWaveSource R V s y := by
    let τ : UnitTime := ⟨s,hs⟩
    rw [show s=τ.val from rfl,unfrozenWaveSource_coe]
    simp only [H,extendUnitPotential,dite_eq_left τ.property,u]
  have hi : waveConeIntegral R H t.val x = waveConeIntegral R (unfrozenWaveSource R V) t.val x := by
    unfold waveConeIntegral
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (s := Icc (0 : ℝ) 1) measurableSet_Icc] with s hs
    unfold waveConeSlice waveSpatialPrimitive
    simp only [hE s hs]
  rw [deterministicWaveEndpoint_fixedPoint hR hB hV.measurable hVB t x,hD]
  unfold unfrozenWaveAmbient
  change 1+R/2*waveConeIntegral R (unfrozenWaveSource R V) t.val x =
    1+R^2*((1/(2*R))*waveConeIntegral R H t.val x)
  rw [hi]
  field_simp

/-- The two first partials of the unfrozen ambient representative. -/
theorem WavePotentialHypA.unfrozenAmbient_firstDerivatives {B R : ℝ} {w : ℝ → ℝ}
    {V : UnitTime → ℝ → ℝ} (hw : WaveTimeModulus w) (hV : WavePotentialHypA B w V)
    (hR : 0 < R) (hB : 0 ≤ B) (t x : ℝ) :
    let H := unfrozenWaveSource R V
    HasDerivAt (unfrozenWaveAmbient R V t)
      (R/2*(waveConeEdge R H t x-waveConeEdge (-R) H t x)) x ∧
    HasDerivAt (fun s => unfrozenWaveAmbient R V s x)
      (R^2/2*(waveConeEdge R H t x+waveConeEdge (-R) H t x)) t := by
  dsimp only
  let H := unfrozenWaveSource R V
  have h := hV.unfrozenSource_spec hw hR hB
  have hc (s : ℝ) : Continuous (H s) := h.1.comp (continuous_const.prodMk continuous_id)
  have hx := (hasDerivAt_waveConeIntegral_space h.1.measurable h.2 hc R t x).const_mul (R/2)
  have ht := (hasDerivAt_waveConeIntegral_time h.1.measurable h.2 hc R t x).const_mul (R/2)
  have hta := ht.const_add 1
  have hcoeff (a : ℝ) : R/2*(R*a) = R^2/2*a := by ring
  rw [hcoeff] at hta
  exact ⟨hx.const_add 1,hta⟩

/-- The printed spatial and time derivatives of the unit-data wave.
The time derivative of the original solution is taken within the
closed unit time interval. -/
theorem WavePotentialHypA.endpoint_firstDerivatives {B R : ℝ} {w : ℝ → ℝ}
    {V : UnitTime → ℝ → ℝ} (hw : WaveTimeModulus w) (hV : WavePotentialHypA B w V)
    (hR : 0 < R) (hB : 0 ≤ B) (t : UnitTime) (x : ℝ) :
    let H := unfrozenWaveSource R V
    HasDerivAt (deterministicWaveEndpoint R V t)
      (R/2*(waveConeEdge R H t.val x-waveConeEdge (-R) H t.val x)) x ∧
    HasDerivWithinAt (fun s => extendUnitPotential (deterministicWaveEndpoint R V) (s,x))
      (R^2/2*(waveConeEdge R H t.val x+waveConeEdge (-R) H t.val x)) (Icc 0 1) t.val := by
  dsimp only
  obtain ⟨hx,ht⟩ := hV.unfrozenAmbient_firstDerivatives hw hR hB t.val x
  have he (s : UnitTime) (y : ℝ) := unfrozenWaveAmbient_eq_endpoint hV hR hB s y
  constructor
  · rw [← funext (he t)]
    exact hx
  · apply ht.hasDerivWithinAt.congr_of_mem _ t.property
    intro s hs
    rw [he ⟨s,hs⟩ x]
    simp only [extendUnitPotential,dite_eq_left hs]

private theorem continuous_fderiv_of_scalar_partials {f A D : ℝ → ℝ → ℝ}
    (hA : Continuous (fun p : ℝ × ℝ => A p.1 p.2))
    (hD : Continuous (fun p : ℝ × ℝ => D p.1 p.2))
    (ht : ∀ t x, HasDerivAt (fun s => f s x) (A t x) t)
    (hx : ∀ t x, HasDerivAt (f t) (D t x) x) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ => f p.1 p.2) := by
  let T := ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)
  have hcA := T.continuous.comp hA
  have hcD := T.continuous.comp hD
  have hF (p : ℝ × ℝ) := (hasStrictFDerivAt_uncurry_coprod
    (u := p) (f := f) (f₁ := fun t x => T (A t x)) (f₂ := fun t x => T (D t x))
    (Eventually.of_forall fun q => (ht q.1 q.2).hasFDerivAt)
    (Eventually.of_forall fun q => (hx q.1 q.2).hasFDerivAt)
    hcA.continuousAt hcD.continuousAt).hasFDerivAt
  have he (p : ℝ × ℝ) :
      ((T (A p.1 p.2)).coprod (T (D p.1 p.2))) =
        A p.1 p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ+D p.1 p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    apply ContinuousLinearMap.ext
    intro q
    simp [T,mul_comm]
  have hEq : fderiv ℝ (fun p : ℝ × ℝ => f p.1 p.2) =
      fun p : ℝ × ℝ => A p.1 p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ+
        D p.1 p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ :=
    funext fun p => (hF p).fderiv.trans (he p)
  apply (contDiff_succ_iff_fderiv (n := 0)).mpr
  refine ⟨fun p => (hF p).differentiableAt,by simp,?_⟩
  rw [hEq,contDiff_zero]
  exact (hA.smul continuous_const).add (hD.smul continuous_const)

/-- A C¹ extension of the unfrozen wave on the closed time interval. -/
theorem WavePotentialHypA.unfrozenAmbient_contDiff_one {B R : ℝ} {w : ℝ → ℝ}
    {V : UnitTime → ℝ → ℝ} (hw : WaveTimeModulus w) (hV : WavePotentialHypA B w V)
    (hR : 0 < R) (hB : 0 ≤ B) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ => unfrozenWaveAmbient R V p.1 p.2) := by
  let H := unfrozenWaveSource R V
  have he := hV.unfrozenSource_spec hw hR hB
  have hc (s : ℝ) : Continuous (H s) := he.1.comp (continuous_const.prodMk continuous_id)
  have hp := continuous_waveConeEdge he.1.measurable he.2 hc R
  have hn := continuous_waveConeEdge he.1.measurable he.2 hc (-R)
  exact continuous_fderiv_of_scalar_partials
    (f := unfrozenWaveAmbient R V)
    (A := fun t x => R^2/2*(waveConeEdge R H t x+waveConeEdge (-R) H t x))
    (D := fun t x => R/2*(waveConeEdge R H t x-waveConeEdge (-R) H t x))
    (continuous_const.mul (hp.add hn)) (continuous_const.mul (hp.sub hn))
    (fun t x => (hV.unfrozenAmbient_firstDerivatives hw hR hB t x).2)
    (fun t x => (hV.unfrozenAmbient_firstDerivatives hw hR hB t x).1)

/-- The Dirichlet interval integral can be written as an oriented
interval integral when the half-length is positive. -/
theorem waveIntervalMeasure_integral_eq_intervalIntegral {L : ℝ} (hL : 0 < L)
    (f : ℝ → ℝ) :
    (∫ x, f x ∂waveIntervalMeasure L) = ∫ x in (-L)..L, f x := by
  have h := (neg_le_self hL.le : -L ≤ L)
  rw [← waveIntervalMeasure_intervalIntegral (f := f) (x := L) ⟨h,le_rfl⟩,
    intervalIntegral.integral_of_le h]
  have he : (waveIntervalMeasure L).restrict (Ioc (-L) L) = waveIntervalMeasure L := by
    unfold waveIntervalMeasure
    rw [Measure.restrict_restrict measurableSet_Ioc,inter_eq_right.mpr Ioo_subset_Ioc_self]
  rw [he]

/-- The shift identity in the projection proof. Integration by parts
against a primitive of H and zero boundary values of ψ transfer the
shift derivative to the spatial derivative of the test. -/
theorem hasDerivAt_waveInterval_shift {L B : ℝ} (hL : 0 < L)
    {H ψ : ℝ → ℝ} (hH : Continuous H) (hB : ∀ x, ‖H x‖ ≤ B)
    (hψ : ContDiff ℝ 1 ψ) (hLeft : ψ (-L)=0) (hRight : ψ L=0) (a : ℝ) :
    HasDerivAt (fun v => ∫ x, H (x+v)*ψ x ∂waveIntervalMeasure L)
      (-(∫ x, H (x+a)*deriv ψ x ∂waveIntervalMeasure L)) a := by
  let F (x : ℝ) := ∫ y in (0 : ℝ)..x, H y
  have hF (x : ℝ) : HasDerivAt F (H x) x :=
    intervalIntegral.integral_hasDerivAt_right (hH.intervalIntegrable 0 x)
      hH.stronglyMeasurable.stronglyMeasurableAtFilter hH.continuousAt
  have hFc : Continuous F := continuous_iff_continuousAt.mpr fun x => (hF x).continuousAt
  have hc := (contDiff_one_iff_deriv.mp hψ).2
  have hShift (a : ℝ) :
      (∫ x, H (x+a)*ψ x ∂waveIntervalMeasure L) =
        -(∫ x, F (x+a)*deriv ψ x ∂waveIntervalMeasure L) := by
    have hf : Continuous (fun x => F (x+a)) := hFc.comp (continuous_id.add_const a)
    have hG : Continuous (fun x => H (x+a)) := hH.comp (continuous_id.add_const a)
    have hd (x : ℝ) : HasDerivAt (fun y => F (y+a)) (H (x+a)) x := by
      simpa only [Function.comp_def,id_eq,mul_one] using
        (hF (x+a)).comp x ((hasDerivAt_id x).add_const a)
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (a := -L) (b := L) hf.continuousOn hψ.continuous.continuousOn
      (fun x _ => hd x) (fun x _ => (hψ.differentiable (by simp) x).hasDerivAt)
      (hG.intervalIntegrable (-L) L) (hc.intervalIntegrable (-L) L)
    simp only [hLeft,hRight,mul_zero,sub_self,zero_sub] at h
    rw [waveIntervalMeasure_integral_eq_intervalIntegral hL,
      waveIntervalMeasure_integral_eq_intervalIntegral hL]
    linarith
  have hFi (a : ℝ) : Integrable (fun x => F (x+a)*deriv ψ x) (waveIntervalMeasure L) :=
    (((hFc.comp (continuous_id.add_const a)).mul hc).continuousOn.integrableOn_compact
      (μ := volume) (isCompact_Icc (a := -L) (b := L))).mono_set Ioo_subset_Icc_self
  let g (a x : ℝ) := F (x+a)*deriv ψ x
  let dg (a x : ℝ) := H (x+a)*deriv ψ x
  have hGc (a : ℝ) : Continuous (dg a) := (hH.comp (continuous_id.add_const a)).mul hc
  have hderiv (x a : ℝ) : HasDerivAt (fun s => g s x) (dg a x) a := by
    have hd := (hF (x+a)).comp a ((hasDerivAt_id a).const_add x)
    simpa only [g,dg,Function.comp_def,id_eq,mul_one] using hd.mul_const (deriv ψ x)
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := -L) (b := L)).exists_bound_of_continuousOn hc.continuousOn
  have hb : ∀ᵐ x ∂waveIntervalMeasure L, ∀ s ∈ (univ : Set ℝ), ‖dg s x‖ ≤ B*C := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo (-L) L) measurableSet_Ioo] with x hx
    intro s _
    change ‖H (x+s)*deriv ψ x‖ ≤ B*C
    rw [norm_mul]
    exact mul_le_mul (hB _) (hC _ (Ioo_subset_Icc_self hx)) (norm_nonneg _) ((norm_nonneg _).trans (hB 0))
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := g) (F' := dg)
    (s := univ) univ_mem (Eventually.of_forall fun a => (hFi a).aestronglyMeasurable)
    (hFi a) (hGc a).aestronglyMeasurable hb (integrable_const (B*C))
    (Eventually.of_forall fun x s _ => hderiv x s)).2.neg
  rw [show (fun v => ∫ x, H (x+v)*ψ x ∂waveIntervalMeasure L) =
    (fun v => -(∫ x, g v x ∂waveIntervalMeasure L)) from funext hShift]
  exact hd

/-- Equation (4.3) with each sum or difference written inside its
integral from zero to the time of evaluation. -/
theorem WavePotentialHypA.endpoint_firstDerivatives_intervalIntegral {B R : ℝ} {w : ℝ → ℝ}
    {V : UnitTime → ℝ → ℝ} (hw : WaveTimeModulus w) (hV : WavePotentialHypA B w V)
    (hR : 0 < R) (hB : 0 ≤ B) (t : UnitTime) (x : ℝ) :
    let H := unfrozenWaveSource R V
    HasDerivAt (deterministicWaveEndpoint R V t)
      (R/2*(∫ s in (0 : ℝ)..t.val, H s (x+R*(t.val-s))-H s (x-R*(t.val-s)))) x ∧
    HasDerivWithinAt (fun s => extendUnitPotential (deterministicWaveEndpoint R V) (s,x))
      (R^2/2*(∫ s in (0 : ℝ)..t.val, H s (x+R*(t.val-s))+H s (x-R*(t.val-s))))
      (Icc 0 1) t.val := by
  dsimp only
  let H := unfrozenWaveSource R V
  have hc := (hV.unfrozenSource_spec hw hR hB).1
  have hp : Continuous (fun s : ℝ => H s (x+R*(t.val-s))) :=
    hc.comp (by fun_prop : Continuous (fun s : ℝ => (s,x+R*(t.val-s))))
  have hm : Continuous (fun s : ℝ => H s (x+(-R)*(t.val-s))) :=
    hc.comp (by fun_prop : Continuous (fun s : ℝ => (s,x+(-R)*(t.val-s))))
  have hi := hp.intervalIntegrable (μ := volume) 0 t.val
  have hj := hm.intervalIntegrable (μ := volume) 0 t.val
  obtain ⟨hx,ht⟩ := hV.endpoint_firstDerivatives hw hR hB t x
  rw [waveConeEdge_eq_intervalIntegral R H t.property,
    waveConeEdge_eq_intervalIntegral (-R) H t.property,← intervalIntegral.integral_sub hi hj] at hx
  rw [waveConeEdge_eq_intervalIntegral R H t.property,
    waveConeEdge_eq_intervalIntegral (-R) H t.property,← intervalIntegral.integral_add hi hj] at ht
  exact ⟨by simpa only [neg_mul,sub_eq_add_neg] using hx,
    by simpa only [neg_mul,sub_eq_add_neg] using ht⟩

end SWEColored
