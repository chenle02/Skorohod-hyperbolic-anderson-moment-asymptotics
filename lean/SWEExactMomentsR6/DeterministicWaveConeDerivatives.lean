module

public import SWEExactMomentsR6.DeterministicWaveConeIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic

/-!
Unqualified numbered references are to the deterministic wave note, arXiv:2611.38873v1.
-/

@[expose] public section
set_option autoImplicit false

open MeasureTheory Set Filter SWER6Amplitude
open scoped Topology

namespace SWEColored

/-- The time integral of the source along one edge of the backward cone.
The sign of c chooses the spatial direction of the edge. -/
noncomputable def waveConeEdge (c : ℝ) (H : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  ∫ s in Icc (0 : ℝ) 1, if s < t then H s (x+c*(t-s)) else 0

private theorem measurable_edgeIntegrand {H : ℝ → ℝ → ℝ}
    (hH : Measurable (fun q : ℝ × ℝ => H q.1 q.2)) (c t x : ℝ) :
    Measurable (fun s : ℝ => if s < t then H s (x+c*(t-s)) else 0) :=
  Measurable.ite (measurableSet_lt measurable_id measurable_const)
    (hH.comp (by fun_prop : Measurable (fun s : ℝ => (s,x+c*(t-s))))) measurable_const

theorem integrable_waveConeEdge {H : ℝ → ℝ → ℝ} {B : ℝ}
    (hH : Measurable (fun q : ℝ × ℝ => H q.1 q.2)) (hB : ∀ s y, ‖H s y‖ ≤ B)
    (c t x : ℝ) :
    IntegrableOn (fun s : ℝ => if s < t then H s (x+c*(t-s)) else 0) (Icc 0 1) := by
  have hB0 := (norm_nonneg (H 0 0)).trans (hB 0 0)
  exact (integrableOn_const (C := B) (hs := measure_Icc_lt_top.ne)).mono'
    (measurable_edgeIntegrand hH c t x).aestronglyMeasurable
    (Eventually.of_forall fun s => by split <;> simp_all)

private theorem ae_ne_on_unitTime (t : ℝ) :
    ∀ᵐ s : ℝ ∂(volume : Measure ℝ).restrict (Icc 0 1), s ≠ t := by
  apply ae_restrict_of_ae
  rw [ae_iff]
  simp

/-- The cone edge integral is continuous, including at slab boundaries,
when the source sections are continuous in space. -/
theorem continuous_waveConeEdge {H : ℝ → ℝ → ℝ} {B : ℝ}
    (hH : Measurable (fun q : ℝ × ℝ => H q.1 q.2)) (hB : ∀ s y, ‖H s y‖ ≤ B)
    (hcont : ∀ s, Continuous (H s)) (c : ℝ) :
    Continuous (fun q : ℝ × ℝ => waveConeEdge c H q.1 q.2) := by
  rw [continuous_iff_continuousAt]
  intro q
  have hB0 := (norm_nonneg (H 0 0)).trans (hB 0 0)
  unfold waveConeEdge
  refine continuousAt_of_dominated (bound := fun _ => B)
    (Eventually.of_forall fun p => (measurable_edgeIntegrand hH c p.1 p.2).aestronglyMeasurable)
    (Eventually.of_forall fun p => Eventually.of_forall fun s => by split <;> simp_all)
    (integrableOn_const (hs := measure_Icc_lt_top.ne)) ?_
  filter_upwards [ae_ne_on_unitTime q.1] with s hs
  have hc : Continuous (fun p : ℝ × ℝ => H s (p.2+c*(p.1-s))) :=
    (hcont s).comp (by fun_prop)
  rcases lt_or_gt_of_ne hs with hlt | hgt
  · refine hc.continuousAt.congr ?_
    filter_upwards [(continuous_fst.continuousAt (x := q)).eventually
      (Ioi_mem_nhds hlt)] with p hp
    exact (ite_eq_left hp).symm
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [(continuous_fst.continuousAt (x := q)).eventually
      (Iio_mem_nhds hgt)] with p hp
    exact (ite_eq_right (not_lt_of_ge hp.le)).symm

private theorem measurable_integrandAlong {H : ℝ → ℝ → ℝ}
    (hH : Measurable (fun q : ℝ × ℝ => H q.1 q.2)) (R t x : ℝ) :
    Measurable (waveConeSlice R H t x) :=
  let hm := measurable_waveSpatialPrimitive hH
  (hm.comp (by fun_prop : Measurable (fun s : ℝ => (s,x+R*max (t-s) 0)))).sub
    (hm.comp (by fun_prop : Measurable (fun s : ℝ => (s,x-R*max (t-s) 0))))

private theorem lipschitz_sliceAlong {H : ℝ → ℝ → ℝ} {B : ℝ}
    (hH : Measurable (fun q : ℝ × ℝ => H q.1 q.2)) (hB : ∀ s y, ‖H s y‖ ≤ B)
    (R t x a b s : ℝ) :
    LipschitzWith (Real.nnabs (2*B*(|b|+|R*a|)))
      (fun u : ℝ => waveConeSlice R H (t+a*u) (x+b*u) s) := by
  have hB0 := (norm_nonneg (H 0 0)).trans (hB 0 0)
  let r (u : ℝ) := R*max (t+a*u-s) 0
  have hr (u v : ℝ) : |r u-r v| ≤ |R*a| *|u-v| := by
    dsimp [r]
    rw [← mul_sub, abs_mul, abs_mul, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg R)
    refine (abs_max_sub_max_le_abs (t+a*u-s) (t+a*v-s) (0 : ℝ)).trans_eq ?_
    rw [show (t+a*u-s)-(t+a*v-s) = a*(u-v) by ring, abs_mul]
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [dist_eq_norm, Real.dist_eq, Real.coe_nnabs, abs_of_nonneg (by positivity)]
  have he (p q w z : ℝ) : (p-q)-(w-z) = (p-w)-(q-z) := by ring
  change ‖(waveSpatialPrimitive H s (x+b*u+r u) -
      waveSpatialPrimitive H s (x+b*u-r u)) -
    (waveSpatialPrimitive H s (x+b*v+r v) -
      waveSpatialPrimitive H s (x+b*v-r v))‖ ≤ _
  rw [he]
  have hp : |(x+b*u+r u)-(x+b*v+r v)| ≤ (|b|+|R*a|)*|u-v| := by
    rw [show (x+b*u+r u)-(x+b*v+r v) = b*(u-v)+(r u-r v) by ring, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (by rw [abs_mul]) (hr u v))
  have hm : |(x+b*u-r u)-(x+b*v-r v)| ≤ (|b|+|R*a|)*|u-v| := by
    rw [show (x+b*u-r u)-(x+b*v-r v) = b*(u-v)+(-(r u-r v)) by ring, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (by rw [abs_mul]) (by simpa only [abs_neg] using hr u v))
  have hplus := (norm_waveSpatialPrimitive_sub_le hH hB s _ _).trans
    (mul_le_mul_of_nonneg_left hp hB0)
  have hminus := (norm_waveSpatialPrimitive_sub_le hH hB s _ _).trans
    (mul_le_mul_of_nonneg_left hm hB0)
  exact (norm_sub_le _ _).trans ((add_le_add hplus hminus).trans_eq (by ring))

private theorem hasDerivAt_sliceAlong {H : ℝ → ℝ → ℝ} {B : ℝ}
    (hH : Measurable (fun q : ℝ × ℝ => H q.1 q.2)) (hB : ∀ s y, ‖H s y‖ ≤ B)
    (hcont : ∀ s, Continuous (H s)) (R t x a b s : ℝ) (hs : s ≠ t) :
    HasDerivAt (fun u : ℝ => waveConeSlice R H (t+a*u) (x+b*u) s)
      (if s < t then (b+R*a)*H s (x+R*(t-s)) - (b-R*a)*H s (x-R*(t-s)) else 0)
      0 := by
  have ht : Continuous (fun u : ℝ => t+a*u) := by fun_prop
  rcases lt_or_gt_of_ne hs with hlt | hgt
  · rw [ite_eq_left hlt]
    have hplus : HasDerivAt (fun u : ℝ => x+b*u+R*(t+a*u-s)) (b+R*a) 0 := by
      simpa only [mul_one, id_eq] using ((hasDerivAt_id (0 : ℝ)).const_mul b |>.const_add x).fun_add
        (((hasDerivAt_id (0 : ℝ)).const_mul a |>.const_add t).sub_const s |>.const_mul R)
    have hminus : HasDerivAt (fun u : ℝ => x+b*u-R*(t+a*u-s)) (b-R*a) 0 := by
      simpa only [mul_one, id_eq] using ((hasDerivAt_id (0 : ℝ)).const_mul b |>.const_add x).fun_sub
        (((hasDerivAt_id (0 : ℝ)).const_mul a |>.const_add t).sub_const s |>.const_mul R)
    have hp := hasDerivAt_waveSpatialPrimitive hH hB s (x+R*(t-s)) (hcont s).continuousAt
    have hm := hasDerivAt_waveSpatialPrimitive hH hB s (x-R*(t-s)) (hcont s).continuousAt
    have hp' := (show HasDerivAt (waveSpatialPrimitive H s) _
      (x+b*(0:ℝ)+R*(t+a*0-s)) by simpa using hp).comp 0 hplus
    have hm' := (show HasDerivAt (waveSpatialPrimitive H s) _
      (x+b*(0:ℝ)-R*(t+a*0-s)) by simpa using hm).comp 0 hminus
    have hderiv := hp'.sub hm'
    simp only [mul_comm (H s _)] at hderiv
    refine hderiv.congr_of_eventuallyEq ?_
    have he : ∀ᶠ u : ℝ in 𝓝 0, s < t+a*u :=
      ht.continuousAt.eventually (Ioi_mem_nhds (by simpa using hlt : s < t+a*(0:ℝ)))
    filter_upwards [he] with u hu
    unfold waveConeSlice
    rw [max_eq_left (sub_nonneg.mpr hu.le)]
    rfl
  · rw [ite_eq_right (not_lt_of_ge hgt.le)]
    refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
    have he : ∀ᶠ u : ℝ in 𝓝 0, t+a*u < s :=
      ht.continuousAt.eventually (Iio_mem_nhds (by simpa using hgt : t+a*(0:ℝ) < s))
    filter_upwards [he] with u hu
    simp [waveConeSlice, max_eq_right (sub_nonpos.mpr hu.le)]

/-- Differentiating the cone integral along an affine line gives the two
edge contributions. Taking the two coordinate directions yields the
Duhamel terms in (3.3). -/
theorem hasDerivAt_waveConeIntegralAlong {H : ℝ → ℝ → ℝ} {B : ℝ}
    (hH : Measurable (fun q : ℝ × ℝ => H q.1 q.2)) (hB : ∀ s y, ‖H s y‖ ≤ B)
    (hcont : ∀ s, Continuous (H s)) (R t x a b : ℝ) :
    HasDerivAt (fun u : ℝ => waveConeIntegral R H (t+a*u) (x+b*u))
      ((b+R*a)*waveConeEdge R H t x - (b-R*a)*waveConeEdge (-R) H t x) 0 := by
  let μ := (volume : Measure ℝ).restrict (Icc 0 1)
  let C := 2*B*(|b|+|R*a|)
  let D (s : ℝ) := if s < t then (b+R*a)*H s (x+R*(t-s)) -
    (b-R*a)*H s (x-R*(t-s)) else 0
  have hB0 := (norm_nonneg (H 0 0)).trans (hB 0 0)
  have hplus := integrable_waveConeEdge hH hB R t x
  have hminus := integrable_waveConeEdge hH hB (-R) t x
  have hD : D = fun s => (b+R*a)*(if s < t then H s (x+R*(t-s)) else 0) -
        (b-R*a)*(if s < t then H s (x+(-R)*(t-s)) else 0) := by
    funext s
    by_cases hs : s < t <;> simp [D, hs, sub_eq_add_neg, neg_mul]
  have hd : AEStronglyMeasurable D μ := by
    rw [hD]
    exact ((hplus.const_mul _).sub (hminus.const_mul _)).aestronglyMeasurable
  have hl : ∀ᵐ s ∂μ, LipschitzOnWith (Real.nnabs C)
      (fun u : ℝ => waveConeSlice R H (t+a*u) (x+b*u) s) univ :=
    Eventually.of_forall fun s => (lipschitz_sliceAlong hH hB R t x a b s).lipschitzOnWith
  have hf : Integrable (waveConeSlice R H (t+a*0) (x+b*0)) μ :=
    waveConeSlice_integrable hB0 hH hB _ _ _
  have hdif : ∀ᵐ s ∂μ, HasDerivAt
      (fun u : ℝ => waveConeSlice R H (t+a*u) (x+b*u) s) (D s) 0 :=
    (ae_ne_on_unitTime t).mono fun s hs => hasDerivAt_sliceAlong hH hB hcont R t x a b s hs
  obtain ⟨_, h⟩ := hasDerivAt_integral_of_dominated_loc_of_lip univ_mem
    (Eventually.of_forall fun u => (measurable_integrandAlong hH R (t+a*u) (x+b*u)).aestronglyMeasurable)
    hf hd hl (integrableOn_const (C := C) (hs := measure_Icc_lt_top.ne)) hdif
  have hi : (∫ s, D s ∂μ) =
      (b+R*a)*waveConeEdge R H t x - (b-R*a)*waveConeEdge (-R) H t x := by
    rw [hD, integral_sub (hplus.const_mul _) (hminus.const_mul _),
      integral_const_mul, integral_const_mul]
    rfl
  rw [hi] at h
  unfold waveConeIntegral
  exact h

/-- On the closed unit time interval, the guarded cone edge integral is
the ordinary integral from 0 to t. -/
theorem waveConeEdge_eq_intervalIntegral (c : ℝ) (H : ℝ → ℝ → ℝ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (x : ℝ) :
    waveConeEdge c H t x = ∫ s in (0 : ℝ)..t, H s (x+c*(t-s)) := by
  unfold waveConeEdge
  change (∫ s in Icc (0 : ℝ) 1, (Iio t).indicator (fun s => H s (x+c*(t-s))) s) = _
  rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
  have he : Iio t ∩ Icc (0 : ℝ) 1 = Ico 0 t := by
    ext s
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.le.trans ht.2⟩⟩
  rw [he, integral_Ico_eq_integral_Ioc, intervalIntegral.integral_of_le ht.1]

theorem hasDerivAt_waveConeIntegral_space {H : ℝ → ℝ → ℝ} {B : ℝ}
    (hH : Measurable (fun q : ℝ × ℝ => H q.1 q.2)) (hB : ∀ s y, ‖H s y‖ ≤ B)
    (hcont : ∀ s, Continuous (H s)) (R t x : ℝ) :
    HasDerivAt (waveConeIntegral R H t)
      (waveConeEdge R H t x - waveConeEdge (-R) H t x) x := by
  have hd := hasDerivAt_waveConeIntegralAlong hH hB hcont R t x 0 1
  have hi : HasDerivAt (fun y : ℝ => y-x) 1 x :=
    (hasDerivAt_id x).sub_const x
  have hd' : HasDerivAt (fun u => waveConeIntegral R H t (x+u))
      (waveConeEdge R H t x - waveConeEdge (-R) H t x) ((fun y : ℝ => y-x) x) := by
    simpa only [mul_zero, zero_mul, add_zero, one_mul, sub_zero, sub_self] using hd
  have hc := HasDerivAt.comp (h := fun y : ℝ => y-x) x hd' hi
  rw [mul_one] at hc
  have he : (fun y : ℝ => waveConeIntegral R H t (x+(y-x))) = waveConeIntegral R H t :=
    funext fun y => by rw [show x+(y-x)=y by ring]
  rw [← he]
  exact hc

theorem hasDerivAt_waveConeIntegral_time {H : ℝ → ℝ → ℝ} {B : ℝ}
    (hH : Measurable (fun q : ℝ × ℝ => H q.1 q.2)) (hB : ∀ s y, ‖H s y‖ ≤ B)
    (hcont : ∀ s, Continuous (H s)) (R t x : ℝ) :
    HasDerivAt (fun u => waveConeIntegral R H u x)
      (R*(waveConeEdge R H t x + waveConeEdge (-R) H t x)) t := by
  have hd := hasDerivAt_waveConeIntegralAlong hH hB hcont R t x 1 0
  have hi : HasDerivAt (fun u : ℝ => u-t) 1 t :=
    (hasDerivAt_id t).sub_const t
  have hd' : HasDerivAt (fun u => waveConeIntegral R H (t+u) x)
      (R*(waveConeEdge R H t x + waveConeEdge (-R) H t x)) ((fun u : ℝ => u-t) t) := by
    have hf : (fun u : ℝ => waveConeIntegral R H (t+1*u) (x+0*u)) =
        fun u => waveConeIntegral R H (t+u) x := funext fun u => by simp
    rw [hf] at hd
    simpa only [mul_one, zero_mul, zero_add, zero_sub, sub_self, mul_add,
      neg_mul, sub_neg_eq_add] using hd
  have hc := HasDerivAt.comp (h := fun u : ℝ => u-t) t hd' hi
  rw [mul_one] at hc
  have he : (fun u : ℝ => waveConeIntegral R H (t+(u-t)) x) =
      fun u => waveConeIntegral R H u x := funext fun u => by rw [show t+(u-t)=u by ring]
  rw [← he]
  exact hc

/-- Extension of the frozen equation's source by zero outside unit time. -/
noncomputable def frozenWaveSource (m : ℕ) (hm : 0 < m) (w : ℝ → ℝ)
    (V : UnitTime → ℝ → ℝ) (R s y : ℝ) : ℝ :=
  extendUnitPotential (frozenWavePotential m hm w V) (s,y) *
    extendUnitPotential (frozenWaveSolution m hm w V R) (s,y)

/-- The ambient representative of the solution in (3.2). -/
noncomputable def frozenWaveAmbient (m : ℕ) (hm : 0 < m) (w : ℝ → ℝ)
    (V : UnitTime → ℝ → ℝ) (R t x : ℝ) : ℝ :=
  (waveCutoffProfile R (x+R*t) + waveCutoffProfile R (x-R*t))/2 +
    R/2 * waveConeIntegral R (frozenWaveSource m hm w V R) t x

theorem frozenWaveAmbient_eq_solution {m : ℕ} (hm : 0 < m) {R B : ℝ}
    (hR : 0 < R) (hB : 0 ≤ B) {w : ℝ → ℝ} (hw : 0 ≤ w (1/(m : ℝ)))
    {V : UnitTime → ℝ → ℝ}
    (hV : Measurable (fun q : UnitTime × ℝ => V q.1 q.2))
    (hV0 : ∀ t x, 0 ≤ V t x) (hVB : ∀ t x, V t x ≤ B) (t : UnitTime) (x : ℝ) :
    frozenWaveAmbient m hm w V R t.val x = frozenWaveSolution m hm w V R t x := by
  obtain ⟨hU, hUB, he⟩ := frozenWaveSolution_spec hm hR hB hw hV hV0 hVB
  let W := frozenWavePotential m hm w V
  have hW := measurable_frozenWavePotential hm w hV
  have hWB (s : UnitTime) (y : ℝ) : |W s y| ≤ B+w (1/(m : ℝ)) := by
    obtain ⟨h0,h1⟩ := frozenWavePotential_nonneg_bounded hm hw hV0 hVB s y
    rwa [abs_of_nonneg h0]
  have hd := waveDuhamelStep_eq_coneIntegral hR (add_nonneg hB hw)
    (Real.cosh_pos _).le hW hU hWB hUB t x
  rw [he t x, hd]
  unfold frozenWaveAmbient frozenWaveSource wavePositionFreeTerm
  congr 1
  rw [← mul_assoc]
  congr 1
  field_simp

theorem frozenWaveSource_spec {m : ℕ} (hm : 0 < m) {R B : ℝ}
    (hR : 0 < R) (hB : 0 ≤ B) {w : ℝ → ℝ} (hw : 0 ≤ w (1/(m : ℝ)))
    {V : UnitTime → ℝ → ℝ}
    (hV : Measurable (fun q : UnitTime × ℝ => V q.1 q.2))
    (hV0 : ∀ t x, 0 ≤ V t x) (hVB : ∀ t x, V t x ≤ B)
    (hVc : ∀ t, Continuous (V t)) :
    Measurable (fun q : ℝ × ℝ => frozenWaveSource m hm w V R q.1 q.2) ∧
    (∀ s y, ‖frozenWaveSource m hm w V R s y‖ ≤
      (B+w (1/(m : ℝ)))*Real.cosh (R*Real.sqrt (B+w (1/(m : ℝ))))) ∧
    ∀ s, Continuous (frozenWaveSource m hm w V R s) := by
  obtain ⟨hU, hUB, _⟩ := frozenWaveSolution_spec hm hR hB hw hV hV0 hVB
  have hW := measurable_frozenWavePotential hm w hV
  refine ⟨(measurable_extendUnitPotential hW).mul (measurable_extendUnitPotential hU), ?_, ?_⟩
  · intro s y
    unfold frozenWaveSource extendUnitPotential
    split
    · rename_i hs
      have h := frozenWavePotential_nonneg_bounded hm hw hV0 hVB ⟨s,hs⟩ y
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg h.1]
      exact mul_le_mul h.2 (hUB _ _) (abs_nonneg _) (add_nonneg hB hw)
    · simp only [zero_mul, norm_zero]
      positivity
  · intro s
    by_cases hs : s ∈ Icc (0 : ℝ) 1
    · let t : UnitTime := ⟨s,hs⟩
      have hU' : Continuous (frozenWaveSolution m hm w V R t) :=
        (continuous_frozenWaveSolution hm hR hB hw hV hV0 hVB).comp
          (continuous_const.prodMk continuous_id)
      have hW' : Continuous (frozenWavePotential m hm w V t) :=
        (hVc (waveBlockStart m (waveBlockIndex m hm t))).add continuous_const
      have he : frozenWaveSource m hm w V R s =
          frozenWavePotential m hm w V t * frozenWaveSolution m hm w V R t := by
        funext y
        simp only [frozenWaveSource, extendUnitPotential, dite_eq_left hs, Pi.mul_apply, t]
      rw [he]
      exact hW'.mul hU'
    · have he : frozenWaveSource m hm w V R s = fun _ => 0 := by
        funext y
        simp only [frozenWaveSource, extendUnitPotential, dite_eq_right hs, zero_mul]
      rw [he]
      exact continuous_const

/-- The two first partial derivatives in (3.3), written in terms of
the cone edge integrals and the derivative of the cutoff profile. -/
theorem frozenWaveAmbient_firstDerivatives {m : ℕ} (hm : 0 < m) {R B : ℝ}
    (hR : 0 < R) (hB : 0 ≤ B) {w : ℝ → ℝ} (hw : 0 ≤ w (1/(m : ℝ)))
    {V : UnitTime → ℝ → ℝ}
    (hV : Measurable (fun q : UnitTime × ℝ => V q.1 q.2))
    (hV0 : ∀ t x, 0 ≤ V t x) (hVB : ∀ t x, V t x ≤ B)
    (hVc : ∀ t, Continuous (V t)) (t x : ℝ) :
    let H := frozenWaveSource m hm w V R
    let χ' := deriv (waveCutoffProfile R)
    HasDerivAt (frozenWaveAmbient m hm w V R t)
      ((χ' (x+R*t)+χ' (x-R*t))/2 +
        R/2*(waveConeEdge R H t x - waveConeEdge (-R) H t x)) x ∧
    HasDerivAt (fun s => frozenWaveAmbient m hm w V R s x)
      ((χ' (x+R*t)*R+χ' (x-R*t)*(-R))/2 +
        R/2*(R*(waveConeEdge R H t x + waveConeEdge (-R) H t x))) t := by
  dsimp only
  obtain ⟨hM, hNorm, hc⟩ := frozenWaveSource_spec hm hR hB hw hV hV0 hVB hVc
  have hχ := (waveCutoffProfile_smooth R).differentiable (by simp)
  have hxp := (hχ (x+R*t)).hasDerivAt.comp x ((hasDerivAt_id x).add_const (R*t))
  have hxm := (hχ (x-R*t)).hasDerivAt.comp x ((hasDerivAt_id x).sub_const (R*t))
  have htp := (hχ (x+R*t)).hasDerivAt.comp t
    (((hasDerivAt_id t).const_mul R).const_add x)
  have htm := (hχ (x-R*t)).hasDerivAt.comp t
    ((hasDerivAt_const t x).fun_sub ((hasDerivAt_id t).const_mul R))
  have hx := hasDerivAt_waveConeIntegral_space hM hNorm hc R t x
  have ht := hasDerivAt_waveConeIntegral_time hM hNorm hc R t x
  constructor
  · unfold frozenWaveAmbient
    simpa only [Function.comp_def, id_eq, mul_one] using
      ((hxp.fun_add hxm).div_const 2).fun_add (hx.const_mul (R/2))
  · unfold frozenWaveAmbient
    simpa only [Function.comp_def, id_eq, mul_one, zero_sub] using
      ((htp.fun_add htm).div_const 2).fun_add (ht.const_mul (R/2))

/-- Both partials in (3.3) are continuous jointly across the interfaces. -/
theorem frozenWaveAmbient_continuous_firstPartials {m : ℕ} (hm : 0 < m) {R B : ℝ}
    (hR : 0 < R) (hB : 0 ≤ B) {w : ℝ → ℝ} (hw : 0 ≤ w (1/(m : ℝ)))
    {V : UnitTime → ℝ → ℝ}
    (hV : Measurable (fun q : UnitTime × ℝ => V q.1 q.2))
    (hV0 : ∀ t x, 0 ≤ V t x) (hVB : ∀ t x, V t x ≤ B)
    (hVc : ∀ t, Continuous (V t)) :
    Continuous (fun q : ℝ × ℝ => deriv (frozenWaveAmbient m hm w V R q.1) q.2) ∧
    Continuous (fun q : ℝ × ℝ => deriv (fun s => frozenWaveAmbient m hm w V R s q.2) q.1) := by
  obtain ⟨hM, hNorm, hc⟩ := frozenWaveSource_spec hm hR hB hw hV hV0 hVB hVc
  let H := frozenWaveSource m hm w V R
  let χ' := deriv (waveCutoffProfile R)
  have hχ : Continuous χ' := (contDiff_one_iff_deriv.mp
    ((waveCutoffProfile_smooth R).of_le (by simp))).2
  let ep (q : ℝ × ℝ) := waveConeEdge R H q.1 q.2
  let em (q : ℝ × ℝ) := waveConeEdge (-R) H q.1 q.2
  have hp : Continuous ep := continuous_waveConeEdge hM hNorm hc _
  have hn : Continuous em := continuous_waveConeEdge hM hNorm hc _
  have hplus : Continuous (fun q : ℝ × ℝ => χ' (q.2+R*q.1)) :=
    hχ.comp (by fun_prop)
  have hminus : Continuous (fun q : ℝ × ℝ => χ' (q.2-R*q.1)) :=
    hχ.comp (by fun_prop)
  constructor
  · have he : (fun q : ℝ × ℝ => deriv (frozenWaveAmbient m hm w V R q.1) q.2) =
        fun q => (χ' (q.2+R*q.1)+χ' (q.2-R*q.1))/2 + R/2*(ep q-em q) := by
      funext q
      exact (frozenWaveAmbient_firstDerivatives hm hR hB hw hV hV0 hVB hVc q.1 q.2).1.deriv
    rw [he]
    exact ((hplus.add hminus).div_const 2).add (continuous_const.mul (hp.sub hn))
  · have he : (fun q : ℝ × ℝ => deriv (fun s => frozenWaveAmbient m hm w V R s q.2) q.1) =
        fun q => (χ' (q.2+R*q.1)*R+χ' (q.2-R*q.1)*(-R))/2 +
          R/2*(R*(ep q+em q)) := by
      funext q
      exact (frozenWaveAmbient_firstDerivatives hm hR hB hw hV hV0 hVB hVc q.1 q.2).2.deriv
    rw [he]
    exact (((hplus.mul continuous_const).add (hminus.mul continuous_const)).div_const 2).add
      (continuous_const.mul (continuous_const.mul (hp.add hn)))

end SWEColored
