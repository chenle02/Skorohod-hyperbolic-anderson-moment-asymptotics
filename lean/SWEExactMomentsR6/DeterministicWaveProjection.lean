module

public import SWEExactMomentsR6.DeterministicWaveUnfrozenDerivatives
import Mathlib.MeasureTheory.Integral.Prod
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

private theorem interval_integrable_of_continuous {L : ℝ} {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable f (waveIntervalMeasure L) :=
  (hf.continuousOn.integrableOn_compact (μ := volume) (isCompact_Icc (a := -L) (b := L))).mono_set
    Ioo_subset_Icc_self

private noncomputable def waveShiftPairing (L : ℝ) (H : ℝ → ℝ → ℝ)
    (φ : ℝ → ℝ) (s a : ℝ) : ℝ :=
  ∫ x, H s (x+a)*φ x ∂waveIntervalMeasure L

private theorem waveShiftPairing_continuous {L B : ℝ} {H : ℝ → ℝ → ℝ} {φ : ℝ → ℝ}
    (hH : Continuous (fun p : ℝ × ℝ => H p.1 p.2)) (hB : ∀ s x, ‖H s x‖ ≤ B)
    (hφ : Continuous φ) :
    Continuous (fun p : ℝ × ℝ => waveShiftPairing L H φ p.1 p.2) := by
  unfold waveShiftPairing
  have hi : Integrable (fun x => B*‖φ x‖) (waveIntervalMeasure L) :=
    interval_integrable_of_continuous (continuous_const.mul hφ.norm)
  refine continuous_of_dominated (bound := fun x => B*‖φ x‖) ?_ ?_ hi ?_
  · intro p
    exact ((hH.comp (by fun_prop : Continuous (fun x : ℝ => (p.1,x+p.2)))).mul hφ).aestronglyMeasurable
  · intro p
    exact Eventually.of_forall fun x => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hB _ _) (norm_nonneg _)
  · exact Eventually.of_forall fun x =>
      (hH.comp (by fun_prop : Continuous (fun p : ℝ × ℝ => (p.1,x+p.2)))).mul continuous_const

private theorem waveShiftPairing_norm_le {L B : ℝ} {H : ℝ → ℝ → ℝ} {φ : ℝ → ℝ}
    (hH : Continuous (fun p : ℝ × ℝ => H p.1 p.2)) (hB : ∀ s x, ‖H s x‖ ≤ B)
    (hφ : Continuous φ) (s a : ℝ) :
    ‖waveShiftPairing L H φ s a‖ ≤ B*(∫ x, ‖φ x‖ ∂waveIntervalMeasure L) := by
  unfold waveShiftPairing
  apply (norm_integral_le_integral_norm _).trans
  rw [← integral_const_mul]
  apply integral_mono
    (interval_integrable_of_continuous ((hH.comp
      (by fun_prop : Continuous (fun x : ℝ => (s,x+a)))).mul hφ).norm)
    (interval_integrable_of_continuous (continuous_const.mul hφ.norm))
  intro x
  change ‖H s (x+a)*φ x‖ ≤ B*‖φ x‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hB _ _) (norm_nonneg _)

private theorem waveShiftPairing_integrated_edge {L B : ℝ} {H : ℝ → ℝ → ℝ} {φ : ℝ → ℝ}
    (hH : Continuous (fun p : ℝ × ℝ => H p.1 p.2)) (hB : ∀ s x, ‖H s x‖ ≤ B)
    (hφ : Continuous φ) (c t : ℝ) :
    (∫ x, waveConeEdge c H t x*φ x ∂waveIntervalMeasure L) =
      waveConeEdge c (waveShiftPairing L H φ) t 0 := by
  let ν := (volume : Measure ℝ).restrict (Icc 0 1)
  let μ := waveIntervalMeasure L
  let F (s x : ℝ) := if s<t then H s (x+c*(t-s))*φ x else 0
  have hM : Measurable (Function.uncurry F) := by
    apply Measurable.ite (measurableSet_lt measurable_fst measurable_const)
    · exact (hH.measurable.comp (by fun_prop :
        Measurable (fun p : ℝ × ℝ => (p.1,p.2+c*(t-p.1))))).mul
          (hφ.measurable.comp measurable_snd)
    · exact measurable_const
  have hk : Integrable (fun _ : ℝ => B) ν := integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hInt : Integrable (Function.uncurry F) (ν.prod μ) := by
    refine (hk.mul_prod (interval_integrable_of_continuous hφ.norm)).mono'
      hM.aestronglyMeasurable (Eventually.of_forall ?_)
    intro p
    change ‖F p.1 p.2‖ ≤ B*‖φ p.2‖
    by_cases hs : p.1<t
    · simp only [F,ite_eq_left hs,norm_mul]
      exact mul_le_mul_of_nonneg_right (hB _ _) (norm_nonneg _)
    · simp only [F,ite_eq_right hs,norm_zero]
      exact mul_nonneg ((norm_nonneg _).trans (hB 0 0)) (norm_nonneg _)
  have hx (x : ℝ) : (∫ s, F s x ∂ν) = waveConeEdge c H t x*φ x := by
    unfold waveConeEdge
    rw [← integral_mul_const]
    apply integral_congr_ae
    exact Eventually.of_forall fun s => by by_cases hs : s<t <;> simp [F,hs]
  have hs (s : ℝ) : (∫ x, F s x ∂μ) =
      if s<t then waveShiftPairing L H φ s (0+c*(t-s)) else 0 := by
    by_cases h : s<t <;> simp [F,h,waveShiftPairing,μ]
  have h := (integral_integral_swap hInt).symm
  simp_rw [hx,hs] at h
  exact h

private theorem waveProjection_integral_hasDerivAt {L : ℝ} {u D : ℝ → ℝ → ℝ}
    (hu : Continuous (fun p : ℝ × ℝ => u p.1 p.2))
    (hD : Continuous (fun p : ℝ × ℝ => D p.1 p.2))
    (hd : ∀ t x, HasDerivAt (fun s => u s x) (D t x) t) (t : ℝ) :
    HasDerivAt (fun s => ∫ x, u s x ∂waveIntervalMeasure L)
      (∫ x, D t x ∂waveIntervalMeasure L) t := by
  let K := Icc (t-1) (t+1) ×ˢ Icc (-L) L
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hD.continuousOn
  have hC (s : ℝ) : Continuous (u s) := hu.comp (continuous_const.prodMk continuous_id)
  have hM : Measurable (D t) := (hD.comp (continuous_const.prodMk continuous_id)).measurable
  have hdom : ∀ᵐ x ∂waveIntervalMeasure L, ∀ s ∈ Icc (t-1) (t+1), ‖D s x‖ ≤ B := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo (-L) L) measurableSet_Ioo] with x hx
    exact fun s hs => hB (s,x) ⟨hs,Ioo_subset_Icc_self hx⟩
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := u) (F' := D)
    (Icc_mem_nhds (by linarith : t-1<t) (by linarith : t<t+1))
    (Eventually.of_forall fun s => (hC s).aestronglyMeasurable)
    (interval_integrable_of_continuous (hC t)) hM.aestronglyMeasurable
    hdom (integrable_const B) (Eventually.of_forall fun x s _ => hd s x)).2

/-- The projection of the actual unfrozen wave onto a spatial weight
uses only the interval, with Lebesgue measure. -/
noncomputable def waveIntervalProjection (R : ℝ) (V : UnitTime → ℝ → ℝ)
    (L : ℝ) (ψ : ℝ → ℝ) (t : UnitTime) : ℝ :=
  ∫ x, deterministicWaveEndpoint R V t x*ψ x ∂waveIntervalMeasure L

private noncomputable def waveIntervalProjection_raw (R : ℝ) (V : UnitTime → ℝ → ℝ)
    (L : ℝ) (ψ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x, unfrozenWaveAmbient R V t x*ψ x ∂waveIntervalMeasure L

private noncomputable def waveIntervalProjection_velocity (R : ℝ) (V : UnitTime → ℝ → ℝ)
    (L : ℝ) (ψ : ℝ → ℝ) (t : ℝ) : ℝ :=
  let H := unfrozenWaveSource R V
  let P := waveShiftPairing L H ψ
  R^2/2*(waveConeEdge R P t 0+waveConeEdge (-R) P t 0)

private theorem waveIntervalProjection_raw_hasDerivAt {B R L : ℝ} {w : ℝ → ℝ}
    {V : UnitTime → ℝ → ℝ} (hw : WaveTimeModulus w) (hV : WavePotentialHypA B w V)
    (hR : 0 < R) (hB : 0 ≤ B) {ψ : ℝ → ℝ} (hψ : Continuous ψ) (t : ℝ) :
    HasDerivAt (waveIntervalProjection_raw R V L ψ)
      (waveIntervalProjection_velocity R V L ψ t) t := by
  let H := unfrozenWaveSource R V
  let W (s x : ℝ) := R^2/2*(waveConeEdge R H s x+waveConeEdge (-R) H s x)
  have hH := hV.unfrozenSource_spec hw hR hB
  have hC (s : ℝ) : Continuous (H s) := hH.1.comp (continuous_const.prodMk continuous_id)
  have hc := hV.unfrozenAmbient_contDiff_one hw hR hB
  have hW : Continuous (fun p : ℝ × ℝ => W p.1 p.2) :=
    continuous_const.mul ((continuous_waveConeEdge hH.1.measurable hH.2 hC R).add
      (continuous_waveConeEdge hH.1.measurable hH.2 hC (-R)))
  have hd := waveProjection_integral_hasDerivAt (L := L)
    (u := fun s x => unfrozenWaveAmbient R V s x*ψ x) (D := fun s x => W s x*ψ x)
    (hc.continuous.mul (hψ.comp continuous_snd)) (hW.mul (hψ.comp continuous_snd))
    (fun s x => ((hV.unfrozenAmbient_firstDerivatives hw hR hB s x).2).mul_const (ψ x)) t
  change HasDerivAt (waveIntervalProjection_raw R V L ψ)
    (∫ x, W t x*ψ x ∂waveIntervalMeasure L) t at hd
  have hI (c : ℝ) : Integrable (fun x => waveConeEdge c H t x*ψ x) (waveIntervalMeasure L) :=
    interval_integrable_of_continuous
      (((continuous_waveConeEdge hH.1.measurable hH.2 hC c).comp
        (continuous_const.prodMk continuous_id)).mul hψ)
  have he : (fun x => W t x*ψ x) = fun x => R^2/2*
      (waveConeEdge R H t x*ψ x+waveConeEdge (-R) H t x*ψ x) := by
    funext x
    dsimp [W]
    ring
  rw [he,integral_const_mul,integral_add (hI R) (hI (-R)),
    waveShiftPairing_integrated_edge hH.1 hH.2 hψ R t,
    waveShiftPairing_integrated_edge hH.1 hH.2 hψ (-R) t] at hd
  exact hd

private theorem waveShiftPairing_edge_continuous {L B : ℝ} {H : ℝ → ℝ → ℝ}
    (hH : Continuous (fun p : ℝ × ℝ => H p.1 p.2)) (hB : ∀ s x, ‖H s x‖ ≤ B)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) (c : ℝ) :
    Continuous (fun t => waveConeEdge c (waveShiftPairing L H ψ) t 0) := by
  have hC := waveShiftPairing_continuous (L := L) hH hB hψ
  have hS (s : ℝ) : Continuous (waveShiftPairing L H ψ s) :=
    hC.comp (continuous_const.prodMk continuous_id)
  exact (continuous_waveConeEdge hC.measurable (waveShiftPairing_norm_le hH hB hψ) hS c).comp
    (continuous_id.prodMk continuous_const)

private noncomputable def waveIntervalProjection_acceleration (R : ℝ) (V : UnitTime → ℝ → ℝ)
    (L : ℝ) (ψ : ℝ → ℝ) (t : ℝ) : ℝ :=
  let H := unfrozenWaveSource R V
  let P' := waveShiftPairing L H (deriv ψ)
  R^2*(waveShiftPairing L H ψ t 0-R/2*(waveConeEdge R P' t 0-waveConeEdge (-R) P' t 0))

private theorem waveIntervalProjection_velocity_continuous {B R L : ℝ} {w : ℝ → ℝ}
    {V : UnitTime → ℝ → ℝ} (hw : WaveTimeModulus w) (hV : WavePotentialHypA B w V)
    (hR : 0 < R) (hB : 0 ≤ B) {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    Continuous (waveIntervalProjection_velocity R V L ψ) := by
  obtain ⟨hC,hH⟩ := hV.unfrozenSource_spec hw hR hB
  unfold waveIntervalProjection_velocity
  exact continuous_const.mul ((waveShiftPairing_edge_continuous hC hH hψ R).add
    (waveShiftPairing_edge_continuous hC hH hψ (-R)))

private theorem waveIntervalProjection_acceleration_continuous {B R L : ℝ} {w : ℝ → ℝ}
    {V : UnitTime → ℝ → ℝ} (hw : WaveTimeModulus w) (hV : WavePotentialHypA B w V)
    (hR : 0 < R) (hB : 0 ≤ B) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) :
    Continuous (waveIntervalProjection_acceleration R V L ψ) := by
  obtain ⟨hC,hH⟩ := hV.unfrozenSource_spec hw hR hB
  have hc := (contDiff_one_iff_deriv.mp hψ).2
  have hp := (waveShiftPairing_continuous (L := L) hC hH hψ.continuous).comp
    (continuous_id.prodMk (continuous_const (y := (0 : ℝ))))
  unfold waveIntervalProjection_acceleration
  exact continuous_const.mul (hp.sub (continuous_const.mul
    ((waveShiftPairing_edge_continuous hC hH hc R).sub
      (waveShiftPairing_edge_continuous hC hH hc (-R)))))

private theorem waveConeEdge_neg_source (c : ℝ) (H : ℝ → ℝ → ℝ) (t x : ℝ) :
    waveConeEdge c (fun s y => -H s y) t x = -waveConeEdge c H t x := by
  unfold waveConeEdge
  rw [← integral_neg]
  apply integral_congr_ae
  exact Eventually.of_forall fun s => by by_cases h : s<t <;> simp [h]

private theorem waveIntervalProjection_velocity_hasDerivAt {B R L : ℝ} (hL : 0 < L)
    {w : ℝ → ℝ} {V : UnitTime → ℝ → ℝ} (hw : WaveTimeModulus w) (hV : WavePotentialHypA B w V)
    (hR : 0 < R) (hB : 0 ≤ B) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hLeft : ψ (-L)=0) (hRight : ψ L=0)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (waveIntervalProjection_velocity R V L ψ)
      (waveIntervalProjection_acceleration R V L ψ t) t := by
  let H := unfrozenWaveSource R V
  let P := waveShiftPairing L H ψ
  let G := waveShiftPairing L H (deriv ψ)
  obtain ⟨hC,hH⟩ := hV.unfrozenSource_spec hw hR hB
  have hψc := (contDiff_one_iff_deriv.mp hψ).2
  have hP := waveShiftPairing_continuous (L := L) hC hH hψ.continuous
  have hG := waveShiftPairing_continuous (L := L) hC hH hψc
  have hPG (s a : ℝ) : HasDerivAt (P s) (-G s a) a :=
    hasDerivAt_waveInterval_shift hL (hC.comp (continuous_const.prodMk continuous_id))
      (hH s) hψ hLeft hRight a
  have hGB (s a : ℝ) : ‖-G s a‖ ≤
      B*Real.cosh (R*Real.sqrt B)*(∫ x, ‖deriv ψ x‖ ∂waveIntervalMeasure L) := by
    rw [norm_neg]
    exact waveShiftPairing_norm_le hC hH hψc s a
  have hA (c : ℝ) := hasDerivAt_waveConeEdge_time
    (H := P) (Hx := fun s a => -G s a)
    hP.measurable (waveShiftPairing_norm_le hC hH hψ.continuous)
    hG.neg.measurable hGB hPG
    (fun s => (hG.comp (continuous_const.prodMk continuous_id)).neg)
    isOpen_Ioo subset_rfl hP.continuousOn c ht 0
  have h := ((hA R).fun_add (hA (-R))).const_mul (R^2/2)
  simp only [waveConeEdge_neg_source] at h
  have he : waveIntervalProjection_acceleration R V L ψ t =
      R^2/2*((P t 0+R*(-waveConeEdge R G t 0))+(P t 0+(-R)*(-waveConeEdge (-R) G t 0))) := by
    change R^2*(P t 0-R/2*(waveConeEdge R G t 0-waveConeEdge (-R) G t 0)) = _
    ring
  rw [he]
  exact h

private theorem waveIntervalProjection_velocity_eq_integral {B R L : ℝ} {w : ℝ → ℝ}
    {V : UnitTime → ℝ → ℝ} (hw : WaveTimeModulus w) (hV : WavePotentialHypA B w V)
    (hR : 0 < R) (hB : 0 ≤ B) {ψ : ℝ → ℝ} (hψ : Continuous ψ) (t : ℝ) :
    waveIntervalProjection_velocity R V L ψ t =
      ∫ x, deriv (fun s => unfrozenWaveAmbient R V s x) t*ψ x ∂waveIntervalMeasure L := by
  let H := unfrozenWaveSource R V
  obtain ⟨hC,hH⟩ := hV.unfrozenSource_spec hw hR hB
  have hS (s : ℝ) : Continuous (H s) := hC.comp (continuous_const.prodMk continuous_id)
  have hi (c : ℝ) : Integrable (fun x => waveConeEdge c H t x*ψ x) (waveIntervalMeasure L) :=
    interval_integrable_of_continuous
      (((continuous_waveConeEdge hC.measurable hH hS c).comp
        (continuous_const.prodMk continuous_id)).mul hψ)
  have hd (x : ℝ) := ((hV.unfrozenAmbient_firstDerivatives hw hR hB t x).2).deriv
  simp_rw [hd]
  have he : (fun x => R^2/2*(waveConeEdge R H t x+waveConeEdge (-R) H t x)*ψ x) =
      fun x => R^2/2*(waveConeEdge R H t x*ψ x+waveConeEdge (-R) H t x*ψ x) :=
    funext fun x => by ring
  rw [he,integral_const_mul,integral_add (hi R) (hi (-R)),
    waveShiftPairing_integrated_edge hC hH hψ R t,waveShiftPairing_integrated_edge hC hH hψ (-R) t]
  rfl

private theorem waveIntervalProjection_acceleration_eq_integral {B R L : ℝ} {w : ℝ → ℝ}
    {V : UnitTime → ℝ → ℝ} (hw : WaveTimeModulus w) (hV : WavePotentialHypA B w V)
    (hR : 0 < R) (hB : 0 ≤ B) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (t : ℝ) :
    waveIntervalProjection_acceleration R V L ψ t = R^2*
      ((∫ x, unfrozenWaveSource R V t x*ψ x ∂waveIntervalMeasure L) -
        ∫ x, deriv (unfrozenWaveAmbient R V t) x*deriv ψ x ∂waveIntervalMeasure L) := by
  let H := unfrozenWaveSource R V
  obtain ⟨hC,hH⟩ := hV.unfrozenSource_spec hw hR hB
  have hS (s : ℝ) : Continuous (H s) := hC.comp (continuous_const.prodMk continuous_id)
  have hψc := (contDiff_one_iff_deriv.mp hψ).2
  have hi (c : ℝ) : Integrable (fun x => waveConeEdge c H t x*deriv ψ x) (waveIntervalMeasure L) :=
    interval_integrable_of_continuous
      (((continuous_waveConeEdge hC.measurable hH hS c).comp
        (continuous_const.prodMk continuous_id)).mul hψc)
  have hd (x : ℝ) := ((hV.unfrozenAmbient_firstDerivatives hw hR hB t x).1).deriv
  simp_rw [hd]
  have he : (fun x => R/2*(waveConeEdge R H t x-waveConeEdge (-R) H t x)*deriv ψ x) =
      fun x => R/2*(waveConeEdge R H t x*deriv ψ x-waveConeEdge (-R) H t x*deriv ψ x) :=
    funext fun x => by ring
  rw [he,integral_const_mul,integral_sub (hi R) (hi (-R)),
    waveShiftPairing_integrated_edge hC hH hψc R t,waveShiftPairing_integrated_edge hC hH hψc (-R) t]
  simp only [waveIntervalProjection_acceleration,waveShiftPairing,add_zero]

private theorem exists_contDiff_two_extension_of_interior_derivative
    {q v a : ℝ → ℝ} (hv : Continuous v) (ha : Continuous a)
    (hq : ∀ t : ℝ, HasDerivAt q (v t) t)
    (hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt v (a t) t) :
    ∃ Q : ℝ → ℝ, ContDiff ℝ 2 Q ∧ EqOn Q q (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt Q (v t) t) ∧
      ∀ t : ℝ, HasDerivAt (deriv Q) (a t) t := by
  let D (t : ℝ) := v 0+∫ s in (0 : ℝ)..t, a s
  let Q (t : ℝ) := q 0+∫ s in (0 : ℝ)..t, D s
  have hD (t : ℝ) : HasDerivAt D (a t) t :=
    (intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable 0 t)
      ha.stronglyMeasurable.stronglyMeasurableAtFilter ha.continuousAt).const_add _
  have hDc : Continuous D := continuous_iff_continuousAt.mpr fun t => (hD t).continuousAt
  have hDc1 : ContDiff ℝ 1 D := contDiff_one_iff_deriv.mpr
    ⟨fun t => (hD t).differentiableAt,by rw [show deriv D = a from funext fun t => (hD t).deriv]; exact ha⟩
  have hQ (t : ℝ) : HasDerivAt Q (D t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hDc.intervalIntegrable 0 t)
      hDc.stronglyMeasurable.stronglyMeasurableAtFilter hDc.continuousAt).const_add _
  have hEq : deriv Q=D := funext fun t => (hQ t).deriv
  have hC2 : ContDiff ℝ 2 Q := (contDiff_succ_iff_deriv (n := 1)).mpr
    ⟨fun t => (hQ t).differentiableAt, by simp, hEq.symm ▸ hDc1⟩
  have hDphys : EqOn D v (Icc 0 1) := by
    intro t ht
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      hv.continuousOn (fun s hs => hd s ⟨hs.1,hs.2.trans_le ht.2⟩)
      (ha.intervalIntegrable 0 t)
    unfold D
    rw [hh]
    ring
  refine ⟨Q,hC2,?_,?_,?_⟩
  · intro t ht
    have hint : (∫ s in (0 : ℝ)..t, D s)=∫ s in (0 : ℝ)..t, v s := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le ht.1]
      exact fun s hs => hDphys ⟨hs.1,hs.2.trans ht.2⟩
    unfold Q
    rw [hint,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hq s) (hv.intervalIntegrable 0 t)]
    ring
  · intro t ht
    rw [← hDphys ht]
    exact hQ t
  · rw [hEq]
    exact hD

/-- The interval projection has a C² extension of its values on the
closed physical time interval. The two derivative formulas are those
for the physical projection, with the extension supplying endpoint
derivatives. -/
theorem waveIntervalProjection_exists_contDiff_extension {B R L : ℝ} (hL : 0 < L)
    {w : ℝ → ℝ} {V : UnitTime → ℝ → ℝ} (hw : WaveTimeModulus w) (hV : WavePotentialHypA B w V)
    (hR : 0 < R) (hB : 0 ≤ B) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hLeft : ψ (-L)=0) (hRight : ψ L=0) :
    ∃ Q : ℝ → ℝ, ContDiff ℝ 2 Q ∧
      (∀ t : UnitTime, Q t.val = waveIntervalProjection R V L ψ t) ∧
      ∀ t : UnitTime,
        HasDerivAt Q (∫ x, deriv (fun s => unfrozenWaveAmbient R V s x) t.val*ψ x
            ∂waveIntervalMeasure L) t.val ∧
        HasDerivAt (deriv Q) (R^2*
          ((∫ x, V t x*deterministicWaveEndpoint R V t x*ψ x ∂waveIntervalMeasure L) -
            ∫ x, deriv (deterministicWaveEndpoint R V t) x*deriv ψ x ∂waveIntervalMeasure L)) t.val := by
  obtain ⟨Q,hQ,hEq,hD,hD2⟩ := exists_contDiff_two_extension_of_interior_derivative
    (waveIntervalProjection_velocity_continuous (L := L) hw hV hR hB hψ.continuous)
    (waveIntervalProjection_acceleration_continuous (L := L) hw hV hR hB hψ)
    (waveIntervalProjection_raw_hasDerivAt hw hV hR hB hψ.continuous)
    (fun _ ht => waveIntervalProjection_velocity_hasDerivAt hL hw hV hR hB hψ hLeft hRight ht)
  have he (t : UnitTime) : unfrozenWaveAmbient R V t.val = deterministicWaveEndpoint R V t :=
    funext (unfrozenWaveAmbient_eq_endpoint hV hR hB t)
  refine ⟨Q,hQ,?_,?_⟩
  · intro t
    rw [hEq t.property]
    unfold waveIntervalProjection_raw waveIntervalProjection
    rw [he t]
  · intro t
    have h1 := hD t.val t.property
    have h2 := hD2 t.val
    rw [waveIntervalProjection_velocity_eq_integral hw hV hR hB hψ.continuous] at h1
    rw [waveIntervalProjection_acceleration_eq_integral hw hV hR hB hψ, he t] at h2
    simp only [unfrozenWaveSource_coe] at h2
    exact ⟨h1,h2⟩

theorem waveIntervalProjection_at_zero {B R L : ℝ} {w : ℝ → ℝ}
    {V : UnitTime → ℝ → ℝ} (hV : WavePotentialHypA B w V)
    (hR : 0 < R) (hB : 0 ≤ B) (ψ : ℝ → ℝ) :
    waveIntervalProjection R V L ψ (⟨0,by simp⟩ : UnitTime) =
      ∫ x, ψ x ∂waveIntervalMeasure L := by
  let t : UnitTime := ⟨0,by simp⟩
  have hVB (s : UnitTime) (y : ℝ) : |V s y| ≤ B := by
    rw [abs_of_nonneg (hV.nonneg s y)]
    exact hV.bounded s y
  have he (x : ℝ) : deterministicWaveEndpoint R V t x=1 := by
    rw [deterministicWaveEndpoint_fixedPoint hR hB hV.measurable hVB]
    simp [t,waveDuhamelStep]
  have he' (x : ℝ) : deterministicWaveEndpoint R V (⟨0,by simp⟩ : UnitTime) x=1 := he x
  unfold waveIntervalProjection
  simp only [he',one_mul]

private theorem unfrozenWaveAmbient_deriv_time_nonneg {B R : ℝ} {w : ℝ → ℝ}
    {V : UnitTime → ℝ → ℝ} (hw : WaveTimeModulus w) (hV : WavePotentialHypA B w V)
    (hR : 0 < R) (hB : 0 ≤ B) (t x : ℝ) :
    0 ≤ deriv (fun s => unfrozenWaveAmbient R V s x) t := by
  have hE (c : ℝ) : 0 ≤ waveConeEdge c (unfrozenWaveSource R V) t x := by
    unfold waveConeEdge
    apply integral_nonneg
    intro s
    change 0 ≤ (if s<t then unfrozenWaveSource R V s (x+c*(t-s)) else 0)
    split
    · exact mul_nonneg (hV.nonneg _ _) (hV.endpoint_pos hR _ _).le
    · exact le_rfl
  rw [((hV.unfrozenAmbient_firstDerivatives hw hR hB t x).2).deriv]
  exact mul_nonneg (by positivity) (add_nonneg (hE R) (hE (-R)))

private theorem waveProjection_gradient_pairing {L : ℝ} (hL : 0 < L)
    {u ψ : ℝ → ℝ} (hu : ContDiff ℝ 1 u) (hψ : ContDiff ℝ 2 ψ) :
    (∫ x, deriv u x*deriv ψ x ∂waveIntervalMeasure L) =
      u L*deriv ψ L-u (-L)*deriv ψ (-L) -
        ∫ x, u x*deriv (deriv ψ) x ∂waveIntervalMeasure L := by
  have huc := (contDiff_one_iff_deriv.mp hu).2
  have hψ1 : ContDiff ℝ 1 (deriv ψ) := ContDiff.deriv' (n := 1) hψ
  have hψc := (contDiff_one_iff_deriv.mp hψ1).2
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := -L) (b := L) hu.continuous.continuousOn hψ1.continuous.continuousOn
    (fun x _ => (hu.differentiable (by simp) x).hasDerivAt)
    (fun x _ => (hψ1.differentiable (by simp) x).hasDerivAt)
    (huc.intervalIntegrable (-L) L) (hψc.intervalIntegrable (-L) L)
  rw [waveIntervalMeasure_integral_eq_intervalIntegral hL,
    waveIntervalMeasure_integral_eq_intervalIntegral hL]
  linarith

/-- Both spatial boundary contributions in the projection equation
are nonnegative. -/
theorem waveIntervalProjection_boundary_nonneg {B L R : ℝ} {w : ℝ → ℝ}
    {V : UnitTime → ℝ → ℝ} (hV : WavePotentialHypA B w V) (hR : 0 < R)
    (t : UnitTime) {W : ℝ → ℝ} (ψ : WaveDirichletEigenfunction L W) :
    0 ≤ deterministicWaveEndpoint R V t (-L)*deriv ψ.value (-L)-
      deterministicWaveEndpoint R V t L*deriv ψ.value L := by
  apply sub_nonneg.mpr
  exact (mul_nonpos_of_nonneg_of_nonpos (hV.endpoint_pos hR t L).le ψ.right_deriv_neg.le).trans
    (mul_nonneg (hV.endpoint_pos hR t (-L)).le ψ.left_deriv_pos.le)

private theorem waveLowerBlock_time_modulus {B : ℝ} {m : ℕ} (hm : 0 < m)
    {w : ℝ → ℝ} {V : UnitTime → ℝ → ℝ} (hw : WaveTimeModulus w)
    (hV : WavePotentialHypA B w V) (i : Fin m) (t : UnitTime)
    (ht : t.val ∈ Icc (waveBlockStart m i).val (((i.val+1 : ℕ) : ℝ)/(m : ℝ))) (x : ℝ) :
    |V t x-V (waveBlockStart m i) x| ≤ w (1/(m : ℝ)) := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hmesh : 1/(m : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity,(div_le_one₀ hm').2 (by exact_mod_cast hm)⟩
  have ht0 : 0 ≤ t.val-(waveBlockStart m i).val := sub_nonneg.mpr ht.1
  have hdiff : t.val-(waveBlockStart m i).val ≤ 1/(m : ℝ) := by
    change t.val-(i.val : ℝ)/(m : ℝ) ≤ _
    have h := sub_le_sub_right ht.2 ((i.val : ℝ)/(m : ℝ))
    rwa [Nat.cast_add,Nat.cast_one,add_div,add_sub_cancel_left] at h
  refine (hV.modulus t (waveBlockStart m i) x).trans ?_
  rw [abs_of_nonneg ht0]
  exact hw.monotone ⟨ht0,hdiff.trans hmesh.2⟩ hmesh hdiff

private theorem waveLowerBlockProjection_second_derivative_lower {B L R : ℝ} (hL : 0 < L)
    {m : ℕ} (hm : 0 < m) {w : ℝ → ℝ} {V : UnitTime → ℝ → ℝ}
    (hw : WaveTimeModulus w) (hV : WavePotentialHypA B w V)
    (hR : 0 < R) (hB : 0 ≤ B) (i : Fin m)
    (ψ : WaveDirichletEigenfunction L (V (waveBlockStart m i))) (t : UnitTime)
    (ht : t.val ∈ Icc (waveBlockStart m i).val (((i.val+1 : ℕ) : ℝ)/(m : ℝ))) :
    R^2*(waveLowerBlockLambda m i L V-w (1/(m : ℝ)))*
        waveIntervalProjection R V L ψ.value t ≤
      R^2*((∫ x, V t x*deterministicWaveEndpoint R V t x*ψ.value x ∂waveIntervalMeasure L) -
        ∫ x, deriv (deterministicWaveEndpoint R V t) x*deriv ψ.value x ∂waveIntervalMeasure L) := by
  let μ := waveIntervalMeasure L
  let u := deterministicWaveEndpoint R V t
  let f := ψ.value
  let lam := waveLowerBlockLambda m i L V
  let d := w (1/(m : ℝ))
  have hU := hV.unfrozenAmbient_contDiff_one hw hR hB
  have hu : ContDiff ℝ 1 u := by
    have h := hU.comp (contDiff_const.prodMk contDiff_id :
      ContDiff ℝ 1 (fun x : ℝ => (t.val,x)))
    have he : (fun x => unfrozenWaveAmbient R V t.val x) = u :=
      funext (unfrozenWaveAmbient_eq_endpoint hV hR hB t)
    change ContDiff ℝ 1 (fun x => unfrozenWaveAmbient R V t.val x) at h
    rwa [he] at h
  have hVt := (hV.contDiffSpace t).continuous
  have hf := ψ.contDiff_value.continuous
  have hf2 : Continuous (deriv (deriv f)) :=
    (contDiff_one_iff_deriv.mp (ContDiff.deriv' (n := 1) ψ.contDiff_value)).2
  have hi : Integrable (fun x => V t x*u x*f x) μ :=
    interval_integrable_of_continuous ((hVt.mul hu.continuous).mul hf)
  have hj : Integrable (fun x => u x*deriv (deriv f) x) μ :=
    interval_integrable_of_continuous (hu.continuous.mul hf2)
  have hparts := waveProjection_gradient_pairing hL hu ψ.contDiff_value
  have hBdy := waveIntervalProjection_boundary_nonneg hV hR t ψ
  have hInt : (∫ x, (lam-d)*(u x*f x) ∂μ) ≤
      ∫ x, V t x*u x*f x+u x*deriv (deriv f) x ∂μ := by
    refine integral_mono_ae ((interval_integrable_of_continuous (hu.continuous.mul hf)).const_mul _)
      (hi.add hj) ?_
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo (-L) L) measurableSet_Ioo] with x hx
    have hDiff : -d ≤ V t x-V (waveBlockStart m i) x :=
      (abs_le.mp (waveLowerBlock_time_modulus hm hw hV i t ht x)).1
    have hneg : 0 ≤ u x*f x := mul_nonneg (hV.endpoint_pos hR t x).le (ψ.positive x hx).le
    have hEig : deriv (deriv f) x = (lam-V (waveBlockStart m i) x)*f x :=
      (ψ.equation x (Ioo_subset_Icc_self hx)).deriv
    change (lam-d)*(u x*f x) ≤ V t x*u x*f x+u x*deriv (deriv f) x
    rw [hEig]
    have h := mul_le_mul_of_nonneg_right hDiff hneg
    nlinarith
  rw [integral_const_mul,integral_add hi hj] at hInt
  change R^2*(lam-d)*(∫ x, u x*f x ∂μ) ≤
    R^2*((∫ x, V t x*u x*f x ∂μ) - ∫ x, deriv u x*deriv f x ∂μ)
  rw [hparts]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg R)
  change _ ≤ (∫ x, V t x*u x*f x ∂μ)- (u L*deriv f L-u (-L)*deriv f (-L)-
    ∫ x, u x*deriv (deriv f) x ∂μ)
  linarith

/-- For an integral-one eigenfunction, the projection starts at one,
is nondecreasing on closed unit time, and satisfies (4.4) on the
closed block. The derivatives come from its C² extension, which
agrees with the physical projection throughout unit time. -/
theorem waveLowerBlockProjection_exists_contDiff_extension {B R L : ℝ} (hL : 0 < L)
    {m : ℕ} (hm : 0 < m) {w : ℝ → ℝ} {V : UnitTime → ℝ → ℝ}
    (hw : WaveTimeModulus w) (hV : WavePotentialHypA B w V)
    (hR : 0 < R) (hB : 0 ≤ B) (i : Fin m)
    (ψ : WaveDirichletEigenfunction L (V (waveBlockStart m i)))
    (hMass : (∫ x, ψ.value x ∂waveIntervalMeasure L)=1) :
    ∃ Q : ℝ → ℝ, ContDiff ℝ 2 Q ∧
      (∀ t : UnitTime, Q t.val = waveIntervalProjection R V L ψ.value t) ∧ Q 0=1 ∧
      MonotoneOn Q (Icc 0 1) ∧ (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ deriv Q t) ∧
      ∀ t : UnitTime, t.val ∈ Icc (waveBlockStart m i).val (((i.val+1 : ℕ) : ℝ)/(m : ℝ)) →
        R^2*(waveLowerBlockLambda m i L V-w (1/(m : ℝ)))*Q t.val ≤ deriv (deriv Q) t.val := by
  obtain ⟨Q,hQ,hEq,hD⟩ := waveIntervalProjection_exists_contDiff_extension hL hw hV hR hB
    (ψ.contDiff_value.of_le (by norm_num)) ψ.left_zero ψ.right_zero
  have h0 : Q 0=1 :=
    (hEq ⟨0,by simp⟩).trans ((waveIntervalProjection_at_zero hV hR hB ψ.value).trans hMass)
  have hDnonneg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ deriv Q t := by
    have he := (hD ⟨t,ht⟩).1.deriv
    rw [he]
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo (-L) L) measurableSet_Ioo] with x hx
    exact mul_nonneg (unfrozenWaveAmbient_deriv_time_nonneg hw hV hR hB t x) (ψ.positive x hx).le
  have hmQ : MonotoneOn Q (Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hQ.continuous.continuousOn
      ((hQ.differentiable (by norm_num)).differentiableOn)
    exact fun t ht => hDnonneg t (interior_subset ht)
  refine ⟨Q,hQ,hEq,h0,hmQ,hDnonneg,?_⟩
  intro t ht
  rw [hEq t,(hD t).2.deriv]
  exact waveLowerBlockProjection_second_derivative_lower hL hm hw hV hR hB i ψ t ht

/-- Throughout a closed block, the potential differs from its value
at the left endpoint by at most one mesh modulus increment. -/
theorem waveBlockStart_variation_le {B : ℝ} {m : ℕ} (hm : 0 < m)
    {w : ℝ → ℝ} {V : UnitTime → ℝ → ℝ} (hw : WaveTimeModulus w)
    (hV : WavePotentialHypA B w V) (i : Fin m) (t : UnitTime)
    (ht : t.val ∈ Icc (waveBlockStart m i).val (((i.val+1 : ℕ) : ℝ)/(m : ℝ))) (x : ℝ) :
    |V t x-V (waveBlockStart m i) x| ≤ w (1/(m : ℝ)) :=
  waveLowerBlock_time_modulus hm hw hV i t ht x

end SWEColored
