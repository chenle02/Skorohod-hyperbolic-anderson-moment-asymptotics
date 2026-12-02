module

public import SWEExactMomentsR6.DeterministicWaveFreezing
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
Unqualified numbered references are to the deterministic wave note, arXiv:2611.38873v1.
-/

@[expose] public section
set_option autoImplicit false

open MeasureTheory Set Filter SWER6Amplitude
open scoped Topology

namespace SWEColored

/-- A spatial primitive of the source at the fixed integration time. -/
noncomputable def waveSpatialPrimitive (H : ℝ → ℝ → ℝ) (s z : ℝ) : ℝ :=
  ∫ y in 0..z, H s y

theorem measurable_waveSpatialPrimitive {H : ℝ → ℝ → ℝ}
    (hH : Measurable (fun p : ℝ × ℝ => H p.1 p.2)) :
    Measurable (fun p : ℝ × ℝ => waveSpatialPrimitive H p.1 p.2) := by
  let P (q : (ℝ × ℝ) × ℝ) := if q.2 ∈ Ioc 0 q.1.2 then H q.1.1 q.2 else 0
  let N (q : (ℝ × ℝ) × ℝ) := if q.2 ∈ Ioc q.1.2 0 then H q.1.1 q.2 else 0
  have hP : Measurable P := Measurable.ite
    ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst.snd))
    (hH.comp (measurable_fst.fst.prodMk measurable_snd)) measurable_const
  have hN : Measurable N := Measurable.ite
    ((measurableSet_lt measurable_fst.snd measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const))
    (hH.comp (measurable_fst.fst.prodMk measurable_snd)) measurable_const
  have he (p : ℝ × ℝ) : waveSpatialPrimitive H p.1 p.2 =
      (∫ y, P (p,y)) - ∫ y, N (p,y) := by
    have hp : (fun y => P (p,y)) = (Ioc 0 p.2).indicator (H p.1) := by
      funext y
      simp [P, indicator_apply]
    have hn : (fun y => N (p,y)) = (Ioc p.2 0).indicator (H p.1) := by
      funext y
      simp [N, indicator_apply]
    rw [hp, hn, integral_indicator measurableSet_Ioc, integral_indicator measurableSet_Ioc]
    rfl
  simp_rw [he]
  exact (hP.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable.sub
    (hN.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

private theorem source_intervalIntegrable {H : ℝ → ℝ → ℝ} {B : ℝ}
    (hH : Measurable (fun p : ℝ × ℝ => H p.1 p.2))
    (hB : ∀ s y, ‖H s y‖ ≤ B) (s a b : ℝ) :
    IntervalIntegrable (H s) volume a b := by
  have hm : Measurable (H s) := hH.comp (measurable_const.prodMk measurable_id)
  have hi (u v : ℝ) : IntegrableOn (H s) (Ioc u v) :=
    (integrableOn_const (C := B) (hs := measure_Ioc_lt_top.ne)).mono' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall (hB s))
  exact ⟨hi a b, hi b a⟩

/-- Applying the spatial primitive at two endpoints gives the actual
oriented integral between them. -/
theorem waveSpatialPrimitive_sub {H : ℝ → ℝ → ℝ} {B : ℝ}
    (hH : Measurable (fun p : ℝ × ℝ => H p.1 p.2))
    (hB : ∀ s y, ‖H s y‖ ≤ B) (s a b : ℝ) :
    waveSpatialPrimitive H s b - waveSpatialPrimitive H s a = ∫ y in a..b, H s y :=
  intervalIntegral.integral_interval_sub_left (source_intervalIntegrable hH hB s 0 b)
    (source_intervalIntegrable hH hB s 0 a)

theorem norm_waveSpatialPrimitive_sub_le {H : ℝ → ℝ → ℝ} {B : ℝ}
    (hH : Measurable (fun p : ℝ × ℝ => H p.1 p.2))
    (hB : ∀ s y, ‖H s y‖ ≤ B) (s a b : ℝ) :
    ‖waveSpatialPrimitive H s b - waveSpatialPrimitive H s a‖ ≤ B*|b-a| := by
  rw [waveSpatialPrimitive_sub hH hB]
  exact intervalIntegral.norm_integral_le_of_norm_le_const (fun y _ => hB s y)

theorem hasDerivAt_waveSpatialPrimitive {H : ℝ → ℝ → ℝ} {B : ℝ}
    (hH : Measurable (fun p : ℝ × ℝ => H p.1 p.2))
    (hB : ∀ s y, ‖H s y‖ ≤ B) (s z : ℝ) (hcont : ContinuousAt (H s) z) :
    HasDerivAt (waveSpatialPrimitive H s) (H s z) z := by
  have hm : Measurable (H s) := hH.comp (measurable_const.prodMk measurable_id)
  exact intervalIntegral.integral_hasDerivAt_right (source_intervalIntegrable hH hB s 0 z)
    hm.aestronglyMeasurable.stronglyMeasurableAtFilter hcont

/-- The spatial integral on the cone slice at integration time s,
set to zero by the coincident limits when s ≥ t. -/
noncomputable def waveConeSlice (R : ℝ) (H : ℝ → ℝ → ℝ) (t x s : ℝ) : ℝ :=
  waveSpatialPrimitive H s (x+R*max (t-s) 0) -
    waveSpatialPrimitive H s (x-R*max (t-s) 0)

/-- Integrate the cone slices over a single fixed unit-time domain. -/
noncomputable def waveConeIntegral (R : ℝ) (H : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  ∫ s in Icc 0 1, waveConeSlice R H t x s

private theorem measurable_waveConeSlice {H : ℝ → ℝ → ℝ}
    (hH : Measurable (fun p : ℝ × ℝ => H p.1 p.2)) (R t x : ℝ) :
    Measurable (waveConeSlice R H t x) := by
  have hprim := measurable_waveSpatialPrimitive hH
  have hplus : Measurable (fun s : ℝ => (s,x+R*max (t-s) 0)) := by fun_prop
  have hminus : Measurable (fun s : ℝ => (s,x-R*max (t-s) 0)) := by fun_prop
  exact (hprim.comp hplus).sub (hprim.comp hminus)

/-- For a bounded measurable source, the cone slices have a genuine
Bochner integral in time. -/
theorem waveConeSlice_integrable {H : ℝ → ℝ → ℝ} {B : ℝ}
    (hB0 : 0 ≤ B) (hH : Measurable (fun p : ℝ × ℝ => H p.1 p.2))
    (hB : ∀ s y, ‖H s y‖ ≤ B) (R t x : ℝ) :
    IntegrableOn (waveConeSlice R H t x) (Icc 0 1) := by
  have hM := measurable_waveConeSlice hH R t x
  have hi : IntegrableOn (fun _ : ℝ => B * (2 * |R| * |t|)) (Icc 0 1) :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  refine hi.mono' hM.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := volume) (s := Icc (0 : ℝ) 1) measurableSet_Icc] with s hs
  unfold waveConeSlice
  refine (norm_waveSpatialPrimitive_sub_le hH hB s _ _).trans ?_
  have hwidth : (x+R*max (t-s) 0) - (x-R*max (t-s) 0) = 2*R*max (t-s) 0 := by ring
  rw [hwidth, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    abs_of_nonneg (le_max_right (t-s) 0)]
  apply mul_le_mul_of_nonneg_left _ hB0
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact max_le (by linarith [le_abs_self t, hs.1]) (abs_nonneg _)

private theorem abs_coneRadius_sub_le (R t u s : ℝ) :
    |R*max (t-s) 0 - R*max (u-s) 0| ≤ |R| * |t-u| := by
  rw [← mul_sub, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have h := abs_max_sub_max_le_abs (t-s) (u-s) (0 : ℝ)
  simpa only [sub_sub_sub_cancel_right] using h

private theorem waveConeSlice_norm_sub_le {H : ℝ → ℝ → ℝ} {B : ℝ}
    (hB0 : 0 ≤ B) (hH : Measurable (fun p : ℝ × ℝ => H p.1 p.2))
    (hB : ∀ s y, ‖H s y‖ ≤ B) (R t x u y s : ℝ) :
    ‖waveConeSlice R H t x s - waveConeSlice R H u y s‖ ≤
      2*B*(|x-y| + |R| * |t-u|) := by
  let a := R*max (t-s) 0
  let b := R*max (u-s) 0
  have hab : |a-b| ≤ |R| * |t-u| := abs_coneRadius_sub_le R t u s
  have hp : |(x+a)-(y+b)| ≤ |x-y| + |R| * |t-u| := by
    rw [show (x+a)-(y+b) = (x-y)+(a-b) by ring]
    exact (abs_add_le _ _).trans (add_le_add le_rfl hab)
  have hm : |(x-a)-(y-b)| ≤ |x-y| + |R| * |t-u| := by
    rw [show (x-a)-(y-b) = (x-y)+(-(a-b)) by ring]
    exact (abs_add_le _ _).trans (by simpa only [abs_neg] using add_le_add (le_refl |x-y|) hab)
  change ‖(waveSpatialPrimitive H s (x+a) - waveSpatialPrimitive H s (x-a)) -
      (waveSpatialPrimitive H s (y+b) - waveSpatialPrimitive H s (y-b))‖ ≤ _
  have he (p q r v : ℝ) : (p-q)-(r-v) = (p-r)-(q-v) := by ring
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  have h₁ := (norm_waveSpatialPrimitive_sub_le hH hB s (y+b) (x+a)).trans
    (mul_le_mul_of_nonneg_left hp hB0)
  have h₂ := (norm_waveSpatialPrimitive_sub_le hH hB s (y-b) (x-a)).trans
    (mul_le_mul_of_nonneg_left hm hB0)
  exact (add_le_add h₁ h₂).trans_eq (by ring)

/-- The cone integral is jointly continuous for a bounded measurable
source. No continuity at the time-block interfaces is needed. -/
theorem continuous_waveConeIntegral {H : ℝ → ℝ → ℝ} {B : ℝ}
    (hB0 : 0 ≤ B) (hH : Measurable (fun p : ℝ × ℝ => H p.1 p.2))
    (hB : ∀ s y, ‖H s y‖ ≤ B) (R : ℝ) :
    Continuous (fun p : ℝ × ℝ => waveConeIntegral R H p.1 p.2) := by
  let C : NNReal := ⟨2*B*(1+|R|), by positivity⟩
  apply (show LipschitzWith C (fun p : ℝ × ℝ => waveConeIntegral R H p.1 p.2) from ?_).continuous
  apply LipschitzWith.of_dist_le_mul
  intro p q
  rw [dist_eq_norm]
  unfold waveConeIntegral
  rw [← integral_sub (waveConeSlice_integrable hB0 hH hB R p.1 p.2)
    (waveConeSlice_integrable hB0 hH hB R q.1 q.2)]
  have hmeasure : ((volume : Measure ℝ).restrict (Icc 0 1)).real univ = 1 := by
    simp [Measure.real, Real.volume_Icc]
  have hn (s : ℝ) : ‖waveConeSlice R H p.1 p.2 s - waveConeSlice R H q.1 q.2 s‖ ≤
      (C : ℝ)*dist p q := by
    refine (waveConeSlice_norm_sub_le hB0 hH hB R p.1 p.2 q.1 q.2 s).trans ?_
    have ht : |p.1-q.1| ≤ dist p q := by rw [Prod.dist_eq, Real.dist_eq]; exact le_max_left _ _
    have hx : |p.2-q.2| ≤ dist p q := by rw [Prod.dist_eq, Real.dist_eq]; exact le_max_right _ _
    change 2*B*(|p.2-q.2| + |R| * |p.1-q.1|) ≤ 2*B*(1+|R|)*dist p q
    refine (mul_le_mul_of_nonneg_left
      (add_le_add hx (mul_le_mul_of_nonneg_left ht (abs_nonneg R))) (by positivity)).trans_eq ?_
    ring
  have h := norm_integral_le_of_norm_le_const
    (μ := (volume : Measure ℝ).restrict (Icc 0 1)) (Filter.Eventually.of_forall hn)
  simpa only [hmeasure, mul_one] using h

private theorem norm_extendedSource_le
    {V F : UnitTime → ℝ → ℝ} {B C : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hVB : ∀ t x, |V t x| ≤ B) (hFC : ∀ t x, |F t x| ≤ C)
    (s y : ℝ) :
    ‖extendUnitPotential V (s,y) * extendUnitPotential F (s,y)‖ ≤ B*C := by
  by_cases hs : s ∈ Icc (0 : ℝ) 1
  · simp only [extendUnitPotential, dite_eq_left hs, norm_mul, Real.norm_eq_abs]
    exact mul_le_mul (hVB ⟨s,hs⟩ y) (hFC ⟨s,hs⟩ y) (abs_nonneg _) hB
  · simp only [extendUnitPotential, dite_eq_right hs, zero_mul, norm_zero]
    exact mul_nonneg hB hC

private theorem integral_waveDuhamelKernel_source_slice {R : ℝ} (hR : 0 < R)
    {H : ℝ → ℝ → ℝ} {B : ℝ} (hH : Measurable (fun p : ℝ × ℝ => H p.1 p.2))
    (hB : ∀ s y, ‖H s y‖ ≤ B) (t : UnitTime) (x s : ℝ) (hs : 0 < s) :
    (∫ y : ℝ, waveDuhamelKernel R t x (s,y) * H s y) =
      (1/(2*R)) * waveConeSlice R H t.val x s := by
  by_cases hst : s < t.val
  · let a := x-R*(t.val-s)
    let b := x+R*(t.val-s)
    have hab : a ≤ b := by dsimp [a,b]; nlinarith [sub_pos.mpr hst]
    have he (y : ℝ) : waveDuhamelKernel R t x (s,y) * H s y =
        (Ioo a b).indicator (fun y => (1/(2*R))*H s y) y := by
      have ht : s ∈ Ioo 0 t.val := ⟨hs,hst⟩
      have hy : |x-y| < R*(t.val-s) ↔ y ∈ Ioo a b := by
        rw [abs_lt]
        change _ ↔ x-R*(t.val-s)<y ∧ y<x+R*(t.val-s)
        constructor <;> intro h <;> exact ⟨by linarith [h.1,h.2], by linarith [h.1,h.2]⟩
      by_cases h : y ∈ Ioo a b
      · simp only [waveDuhamelKernel, ite_eq_left ht, waveKernel, ite_eq_left (hy.mpr h),
          indicator_of_mem h]
      · simp only [waveDuhamelKernel, ite_eq_left ht, waveKernel, ite_eq_right (mt hy.mp h),
          zero_mul, indicator_of_notMem h]
    simp_rw [he]
    rw [integral_indicator measurableSet_Ioo, integral_const_mul]
    unfold waveConeSlice
    rw [max_eq_left (sub_nonneg.mpr hst.le), waveSpatialPrimitive_sub hH hB,
      intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  · have ht : s ∉ Ioo 0 t.val := fun h => hst h.2
    simp only [waveDuhamelKernel, ite_eq_right ht, zero_mul, integral_zero, waveConeSlice,
      max_eq_right (sub_nonpos.mpr (le_of_not_gt hst)), mul_zero, add_zero, sub_zero,
      sub_self]

/-- The existing real Duhamel step equals the moving spatial integral
over the fixed unit-time domain, with the factor 1/(2R). -/
theorem waveDuhamelStep_eq_coneIntegral {R : ℝ} (hR : 0 < R)
    {V F : UnitTime → ℝ → ℝ} {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hV : Measurable (fun q : UnitTime × ℝ => V q.1 q.2))
    (hF : Measurable (fun q : UnitTime × ℝ => F q.1 q.2))
    (hVB : ∀ t x, |V t x| ≤ B) (hFC : ∀ t x, |F t x| ≤ C)
    (t : UnitTime) (x : ℝ) :
    waveDuhamelStep R V F t x =
      (1/(2*R)) * waveConeIntegral R
        (fun s y => extendUnitPotential V (s,y) * extendUnitPotential F (s,y)) t.val x := by
  let H (s y : ℝ) := extendUnitPotential V (s,y) * extendUnitPotential F (s,y)
  have hh : Measurable (fun q : ℝ × ℝ => H q.1 q.2) :=
    (measurable_extendUnitPotential hV).mul (measurable_extendUnitPotential hF)
  have hb (s y : ℝ) : ‖H s y‖ ≤ B*C := norm_extendedSource_le hB hC hVB hFC s y
  have hi := waveDuhamelStep_integrable hR hB hC hV hF hVB hFC t x
  rw [waveDuhamelStep_eq_integral_kernel, waveDuhamelMeasure, integral_prod _ hi]
  change (∫ s in Icc 0 1, ∫ y : ℝ, waveDuhamelKernel R t x (s,y) *
    extendUnitPotential V (s,y) * extendUnitPotential F (s,y)) =
    (1/(2*R)) * waveConeIntegral R H t.val x
  unfold waveConeIntegral
  rw [← integral_const_mul]
  apply integral_congr_ae
  have hne : ∀ᵐ s : ℝ ∂(volume : Measure ℝ).restrict (Icc 0 1), s ≠ 0 := by
    apply ae_restrict_of_ae
    rw [ae_iff]
    simp
  filter_upwards [ae_restrict_mem (μ := volume) (s := Icc (0 : ℝ) 1) measurableSet_Icc, hne] with s hs hn
  have h := integral_waveDuhamelKernel_source_slice hR hh hb t x s (lt_of_le_of_ne hs.1 (Ne.symm hn))
  simpa only [H, mul_assoc] using h

/-- The Duhamel step is jointly continuous for bounded real data. -/
theorem continuous_waveDuhamelStep {R : ℝ} (hR : 0 < R)
    {V F : UnitTime → ℝ → ℝ} {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hV : Measurable (fun q : UnitTime × ℝ => V q.1 q.2))
    (hF : Measurable (fun q : UnitTime × ℝ => F q.1 q.2))
    (hVB : ∀ t x, |V t x| ≤ B) (hFC : ∀ t x, |F t x| ≤ C) :
    Continuous (fun q : UnitTime × ℝ => waveDuhamelStep R V F q.1 q.2) := by
  let H (s y : ℝ) := extendUnitPotential V (s,y) * extendUnitPotential F (s,y)
  have hh : Measurable (fun q : ℝ × ℝ => H q.1 q.2) :=
    (measurable_extendUnitPotential hV).mul (measurable_extendUnitPotential hF)
  have h := continuous_waveConeIntegral (mul_nonneg hB hC) hh
    (norm_extendedSource_le hB hC hVB hFC) R
  have he : (fun q : UnitTime × ℝ => waveDuhamelStep R V F q.1 q.2) =
      fun q => (1/(2*R)) * waveConeIntegral R H q.1.val q.2 :=
    funext fun q => waveDuhamelStep_eq_coneIntegral hR hB hC hV hF hVB hFC q.1 q.2
  rw [he]
  exact continuous_const.mul (h.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))

/-- The Picard solution is jointly continuous when the free wave term
is continuous, with no continuity assumption in time on the potential. -/
theorem continuous_freeWaveSolution {R : ℝ} (hR : 0 < R)
    {V F : UnitTime → ℝ → ℝ} {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hV : Measurable (fun q : UnitTime × ℝ => V q.1 q.2))
    (hF : Continuous (fun q : UnitTime × ℝ => F q.1 q.2))
    (hVB : ∀ t x, |V t x| ≤ B) (hFC : ∀ t x, |F t x| ≤ C) :
    Continuous (fun q : UnitTime × ℝ => freeWaveSolution R V F q.1 q.2) := by
  let U := freeWaveSolution R V F
  have hUm : Measurable (fun q : UnitTime × ℝ => U q.1 q.2) :=
    measurable_freeWaveSolution R hV hF.measurable
  have hUC (s : UnitTime) (y : ℝ) : |U s y| ≤ C*Real.cosh (R*Real.sqrt B) :=
    freeWaveSolution_norm_le hR hB hC hV hF.measurable hVB hFC s y
  have hstep := continuous_waveDuhamelStep hR hB (mul_nonneg hC (Real.cosh_pos _).le)
    hV hUm hVB hUC
  have he : (fun q : UnitTime × ℝ => U q.1 q.2) =
      fun q => F q.1 q.2 + R^2 * waveDuhamelStep R V U q.1 q.2 :=
    funext fun q => freeWaveSolution_fixedPoint hR hB hC hV hF.measurable hVB hFC q.1 q.2
  change Continuous (fun q : UnitTime × ℝ => U q.1 q.2)
  rw [he]
  exact hF.add (continuous_const.mul hstep)

/-- Freezing preserves the continuous first spatial derivative required in
Hypothesis A(b) of the deterministic wave note. -/
theorem frozenWaveBlock_contDiff_one {m : ℕ} (w : ℝ → ℝ)
    {V : UnitTime → ℝ → ℝ} (hV : ∀ t, ContDiff ℝ 1 (V t)) (i : Fin m) :
    ContDiff ℝ 1 (frozenWaveBlock m w V i) :=
  (hV (waveBlockStart m i)).add contDiff_const

/-- The solution of (3.2) with frozen potential and cutoff displacement
is continuous jointly in time and space, including at slab boundaries. -/
theorem continuous_frozenWaveSolution {m : ℕ} (hm : 0 < m) {R B : ℝ}
    (hR : 0 < R) (hB : 0 ≤ B) {w : ℝ → ℝ} (hw : 0 ≤ w (1/(m : ℝ)))
    {V : UnitTime → ℝ → ℝ}
    (hV : Measurable (fun q : UnitTime × ℝ => V q.1 q.2))
    (hV0 : ∀ t x, 0 ≤ V t x) (hVB : ∀ t x, V t x ≤ B) :
    Continuous (fun q : UnitTime × ℝ => frozenWaveSolution m hm w V R q.1 q.2) := by
  have hW := measurable_frozenWavePotential hm w hV
  have hWB (t : UnitTime) (x : ℝ) :
      |frozenWavePotential m hm w V t x| ≤ B+w (1/(m : ℝ)) := by
    obtain ⟨h0,h1⟩ := frozenWavePotential_nonneg_bounded hm hw hV0 hVB t x
    rwa [abs_of_nonneg h0]
  have hχ := (waveCutoffProfile_smooth R).continuous
  have hχB (x : ℝ) : |waveCutoffProfile R x| ≤ 1 := by
    obtain ⟨h0,h1⟩ := waveCutoffProfile_bounds R x
    rwa [abs_of_nonneg h0]
  have hRt : Continuous (fun q : UnitTime × ℝ => R*q.1.val) :=
    continuous_const.mul (continuous_subtype_val.comp continuous_fst)
  have hF : Continuous (fun q : UnitTime × ℝ =>
      wavePositionFreeTerm R (waveCutoffProfile R) q.1 q.2) :=
    ((hχ.comp (continuous_snd.add hRt)).add
      (hχ.comp (continuous_snd.sub hRt))).div_const 2
  exact continuous_freeWaveSolution hR (add_nonneg hB hw) zero_le_one hW hF hWB
    (wavePositionFreeTerm_measurable_bounded R hχ.measurable hχB).2

end SWEColored
