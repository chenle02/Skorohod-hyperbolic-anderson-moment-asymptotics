module

public import SWEExactMomentsR6.DeterministicWaveBlockGrowth
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic

/-!
Unqualified numbered references are to the deterministic wave note, arXiv:2611.38873v1.
-/

@[expose] public section
set_option autoImplicit false

open MeasureTheory Set Filter
open scoped Topology ENNReal ContDiff

namespace SWEColored

private theorem smoothBump_exists_integral_one :
    ∃ η : ℝ → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ (∫ x, η x)=1 := by
  let b := (waveCutoffBump : ℝ → ℝ)
  have hb : ContDiff ℝ ∞ b := waveCutoffBump.contDiff
  have hbc : HasCompactSupport b := waveCutoffBump.hasCompactSupport
  have hb0 : b 0=1 := waveCutoffBump.one_of_mem_closedBall (by simp [waveCutoffBump])
  have hI : Integrable b := hb.continuous.integrable_of_hasCompactSupport hbc
  have hpos : 0 < ∫ x, b x :=
    integral_pos_of_integrable_nonneg_nonzero (x := (0 : ℝ)) hb.continuous hI
      (fun x => waveCutoffBump.nonneg) (by rw [hb0]; norm_num)
  let c := (∫ x, b x)⁻¹
  refine ⟨fun x => c*b x,contDiff_const.mul hb,hbc.mul_left,?_⟩
  rw [integral_const_mul]
  exact inv_mul_cancel₀ hpos.ne'

private theorem smooth_meanZero_exists_compact_primitive {θ : ℝ → ℝ}
    (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ) (hInt : (∫ x, θ x)=0) :
    ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ deriv F=θ := by
  obtain ⟨R,hR⟩ := hθc.isBounded.exists_norm_le
  let M := |R|+1
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hzero (x : ℝ) (hx : x ∉ Icc (-M) M) : θ x=0 := by
    by_contra! h
    have hx' := hR x (subset_tsupport _ h)
    exact hx (abs_le.mp ((by simpa only [Real.norm_eq_abs] using hx' : |x| ≤ R).trans
      (by dsimp [M]; linarith [le_abs_self R])))
  let F (x : ℝ) := ∫ y in (-M)..x, θ y
  have hd (x : ℝ) : HasDerivAt F (θ x) x :=
    intervalIntegral.integral_hasDerivAt_right (hθ.continuous.intervalIntegrable (-M) x)
      hθ.continuous.stronglyMeasurable.stronglyMeasurableAtFilter hθ.continuous.continuousAt
  have he : deriv F=θ := funext fun x => (hd x).deriv
  have hF : ContDiff ℝ ∞ F := contDiff_infty_iff_deriv.mpr
    ⟨fun x => (hd x).differentiableAt,he.symm ▸ hθ⟩
  have hMid : (∫ x in (-M)..M, θ x)=0 := by
    rw [intervalIntegral.integral_of_le (neg_le_self hM),← integral_Icc_eq_integral_Ioc,
      setIntegral_eq_integral_of_forall_compl_eq_zero hzero,hInt]
  have hOut (x : ℝ) (hx : x ∉ Icc (-M) M) : F x=0 := by
    rcases not_and_or.mp (show ¬(-M ≤ x ∧ x ≤ M) from hx) with hl | hr
    · unfold F
      rw [intervalIntegral.integral_of_ge (le_of_not_ge hl), integral_Ioc_eq_integral_Ioo]
      have hz : (∫ y in Ioo x (-M), θ y)=0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun y hy => hzero y
          (fun hh => not_lt_of_ge hh.1 hy.2)
      rw [hz,neg_zero]
    · have hi : (∫ y in M..x, θ y)=0 := by
        rw [intervalIntegral.integral_of_le (le_of_not_ge hr)]
        exact setIntegral_eq_zero_of_forall_eq_zero fun y hy => hzero y
          (fun hh => not_lt_of_ge hh.2 hy.1)
      have hh := intervalIntegral.integral_add_adjacent_intervals
        (hθ.continuous.intervalIntegrable (μ := volume) (-M) M) (hθ.continuous.intervalIntegrable M x)
      rw [hMid,hi,zero_add] at hh
      exact hh.symm
  refine ⟨F,hF,?_,he⟩
  apply (isCompact_Icc (a := -M) (b := M)).of_isClosed_subset isClosed_closure
  apply closure_minimal _ isClosed_Icc
  intro x hx
  by_contra! hx'
  exact hx (hOut x hx')

private theorem memLp_mul_smoothTest_integrable {f θ : ℝ → ℝ} (hf : MemLp f 2 volume)
    (hθ : Continuous θ) (hθc : HasCompactSupport θ) :
    Integrable (fun x => f x*θ x) :=
  memLp_one_iff_integrable.mp (hf.fun_mul (hθ.memLp_of_hasCompactSupport (μ := volume) (p := 2) hθc))

/-- A real L² representative with zero distributional derivative is
almost everywhere constant. Smooth mean-zero tests are derivatives of
compact smooth primitives, so the fundamental lemma applies. -/
theorem ae_eq_const_of_weakSpatialDerivative_zero {f : ℝ → ℝ} (hf : MemLp f 2 volume)
    (h : IsWeakSpatialDerivative f (fun _ => 0)) :
    ∃ c : ℝ, f =ᵐ[volume] fun _ => c := by
  obtain ⟨η,hη,hηc,hη1⟩ := smoothBump_exists_integral_one
  let c := ∫ x, f x*η x
  refine ⟨c,?_⟩
  apply ae_eq_of_integral_contDiff_smul_eq (hf.locallyIntegrable (by norm_num)) (locallyIntegrable_const c)
  intro φ hφ hφc
  let a := ∫ x, φ x
  let θ (x : ℝ) := φ x-a*η x
  have hθ : ContDiff ℝ ∞ θ := hφ.sub (contDiff_const.mul hη)
  have hθc : HasCompactSupport θ := hφc.sub hηc.mul_left
  have hθ0 : (∫ x, θ x)=0 := by
    unfold θ
    rw [integral_sub (hφ.continuous.integrable_of_hasCompactSupport hφc)
      ((hη.continuous.integrable_of_hasCompactSupport hηc).const_mul a),
      integral_const_mul,hη1,mul_one,sub_self]
  obtain ⟨F,hF,hFc,hD⟩ := smooth_meanZero_exists_compact_primitive hθ hθc hθ0
  have hEq : (∫ x, f x*θ x)=0 := by simpa only [hD,zero_mul,integral_zero,neg_zero] using h F hF hFc
  have hi := memLp_mul_smoothTest_integrable hf hφ.continuous hφc
  have hj := memLp_mul_smoothTest_integrable hf hη.continuous hηc
  have hs : (fun x => f x*θ x) = fun x => f x*φ x-a*(f x*η x) := by
    funext x
    dsimp [θ]
    ring
  rw [hs,integral_sub hi (hj.const_mul a),integral_const_mul,sub_eq_zero] at hEq
  change (∫ x, φ x*f x) = ∫ x, φ x*c
  simp_rw [mul_comm (φ _)]
  rw [integral_const_mul]
  calc
    (∫ x, f x*φ x) = a*c := hEq
    _ = c*a := mul_comm _ _

private theorem integral_gradient_zero_of_weak_supported {L : ℝ} (hL : 0 < L)
    {f df : ℝ → ℝ} (hw : IsWeakSpatialDerivative f df)
    (hf : ∀ᵐ x ∂volume, x ∉ Ioo (-L) L → f x=0)
    (hd : ∀ᵐ x ∂volume, x ∉ Ioo (-L) L → df x=0) :
    (∫ x, df x)=0 := by
  let R := L+1
  have hR : 0 < R := by dsimp [R]; positivity
  let χ := waveCutoffProfile R
  have hc : ContDiff ℝ ∞ χ := waveCutoffProfile_smooth R
  have hcs : HasCompactSupport χ := by
    apply (isCompact_Icc (a := -(2*(R+1))) (b := 2*(R+1))).of_isClosed_subset isClosed_closure
    apply closure_minimal _ isClosed_Icc
    intro x hx
    by_contra! hh
    exact hx (waveCutoffProfile_zero_outside hR x (lt_of_not_ge (fun h => hh (abs_le.mp h))))
  have hOne (x : ℝ) (hx : x ∈ Ioo (-L) L) : χ x=1 :=
    waveCutoffProfile_one_on_cone hR (show x ∈ Icc (-R) R from
      ⟨by dsimp [R]; linarith [hx.1],by dsimp [R]; linarith [hx.2]⟩)
  have hD (x : ℝ) (hx : x ∈ Ioo (-L) L) : deriv χ x=0 := by
    have he : χ =ᶠ[𝓝 x] (fun _ => 1) := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      exact hOne y hy
    exact ((hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq he).deriv
  have hLhs : (∫ x, f x*deriv χ x)=0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hf] with x hx
    change f x*deriv χ x=0
    by_cases h : x ∈ Ioo (-L) L
    · rw [hD x h,mul_zero]
    · rw [hx h,zero_mul]
  have hRhs : (∫ x, df x*χ x) = ∫ x, df x := by
    apply integral_congr_ae
    filter_upwards [hd] with x hx
    by_cases h : x ∈ Ioo (-L) L
    · rw [hOne x h,mul_one]
    · rw [hx h,zero_mul]
  have h := hw χ hc hcs
  rw [hLhs,hRhs] at h
  linarith

/-- A compactly supported weak Sobolev section with value and
gradient vanishing almost everywhere off the interval belongs to
the interval primitive model. -/
theorem exists_waveDirichletSection_of_weak_supported {L : ℝ} (hL : 0 < L)
    {f df : ℝ → ℝ} (hf : MemLp f 2 volume) (hd : MemLp df 2 volume)
    (hw : IsWeakSpatialDerivative f df)
    (hf0 : ∀ᵐ x ∂volume, x ∉ Ioo (-L) L → f x=0)
    (hd0 : ∀ᵐ x ∂volume, x ∉ Ioo (-L) L → df x=0) :
    ∃ g : WaveDirichletSection L, g.value =ᵐ[volume] f ∧ g.zeroGradient =ᵐ[volume] df := by
  let μ := waveIntervalMeasure L
  have hdp : MemLp df 2 μ := hd.restrict _
  let p := hdp.toLp df
  have hpe : p =ᵐ[μ] df := hdp.coeFn_toLp
  have hD0 : (∫ x, df x)=0 := integral_gradient_zero_of_weak_supported hL hw hf0 hd0
  have hP0 : (∫ x, p x ∂μ)=0 := by
    rw [integral_congr_ae hpe]
    change (∫ x in Ioo (-L) L, df x)=0
    rw [setIntegral_eq_integral_of_ae_compl_eq_zero hd0,hD0]
  let g : WaveDirichletSection L := ⟨p,hP0⟩
  have hgrad : g.zeroGradient =ᵐ[volume] df := by
    refine ae_of_ae_restrict_of_ae_restrict_compl (Ioo (-L) L) ?_ ?_
    · filter_upwards [hpe,ae_restrict_mem (μ := volume) (s := Ioo (-L) L) measurableSet_Ioo] with x hx hm
      exact (indicator_of_mem hm _).trans hx
    · filter_upwards [ae_restrict_of_ae (s := (Ioo (-L) L)ᶜ) hd0,
        ae_restrict_mem (μ := volume) (s := (Ioo (-L) L)ᶜ) measurableSet_Ioo.compl] with x hx hm
      exact (indicator_of_notMem hm _).trans (hx hm).symm
  have hWeak : IsWeakSpatialDerivative (fun x => f x-g.value x) (fun _ => 0) := by
    intro φ hφ hφc
    have hc := hφ.continuous_deriv (by simp)
    have hi := memLp_mul_smoothTest_integrable hf hc hφc.deriv
    have hj := memLp_mul_smoothTest_integrable g.value_memLp hc hφc.deriv
    have he := g.weakDerivative φ hφ hφc
    have he' : (∫ x, g.zeroGradient x*φ x)=∫ x, df x*φ x :=
      integral_congr_ae (hgrad.mono fun x hx => by simp only [hx])
    rw [he'] at he
    simp_rw [sub_mul]
    rw [integral_sub hi hj,he,hw φ hφ hφc]
    simp
  obtain ⟨c,hc⟩ := ae_eq_const_of_weakSpatialDerivative_zero
    (show MemLp (fun x => f x-g.value x) 2 volume from hf.sub g.value_memLp) hWeak
  have hC : c=0 := by
    by_contra hn
    have h : ∀ᵐ x : ℝ ∂volume, x ≤ L := by
      filter_upwards [hc,hf0] with x hx hfx
      by_contra! hlt
      have hu := hfx (fun hh => not_lt_of_ge hlt.le hh.2)
      have hv := g.value_eq_zero_right hlt.le
      apply hn
      change f x-g.value x=c at hx
      rw [hu,hv,sub_self] at hx
      exact hx.symm
    rw [ae_iff] at h
    have ht : volume (Ioi L)=0 := by
      change volume {x : ℝ | L<x}=0
      simpa only [not_le] using h
    rw [Real.volume_Ioi] at ht
    exact ENNReal.top_ne_zero ht
  refine ⟨g,hc.mono ?_,hgrad⟩
  intro x hx
  have h : f x-g.value x=0 := hx.trans hC
  exact (sub_eq_zero.mp h).symm

/-- The interval mass and both form integrals agree with the given
whole-line representatives of a section and its zero-extended gradient. -/
theorem WaveDirichletSection.integrals_of_ae {L : ℝ} (g : WaveDirichletSection L)
    {f df : ℝ → ℝ} (hf : g.value =ᵐ[volume] f) (hd : g.zeroGradient =ᵐ[volume] df)
    (W : ℝ → ℝ) :
    (∫ x, (g.value x)^2 ∂waveIntervalMeasure L) = (∫ x, (f x)^2) ∧
      waveIntervalRayleighForm W g = (∫ x, W x*(f x)^2)-(∫ x, (df x)^2) := by
  constructor
  · have he := g.sq_integral_eq_interval (fun _ => 1)
    simp only [one_mul] at he
    rw [← he]
    exact integral_congr_ae (hf.mono fun x hx => by simp only [hx])
  · unfold waveIntervalRayleighForm
    rw [← g.sq_integral_eq_interval W,← g.zeroGradient_sq_integral_eq_interval]
    have he : (∫ x, W x*(g.value x)^2) = ∫ x, W x*(f x)^2 :=
      integral_congr_ae (hf.mono fun x hx => by simp only [hx])
    have hf' : (∫ x, (g.zeroGradient x)^2) = ∫ x, (df x)^2 :=
      integral_congr_ae (hd.mono fun x hx => by simp only [hx])
    rw [he,hf']

/-- The interval Rayleigh value is monotone under enlarging its
positive half-length, by exact zero extension of the old tests. -/
theorem waveIntervalLambda_mono {L K B : ℝ} (hL : 0 < L) (hLK : L ≤ K)
    {W : ℝ → ℝ} (hWm : Measurable W) (hWB : ∀ x, |W x| ≤ B) :
    waveIntervalLambda L W ≤ waveIntervalLambda K W := by
  apply csSup_le (waveIntervalRayleigh_range_nonempty hL W)
  rintro _ ⟨g,rfl⟩
  let f := g.val.value
  let df := g.val.zeroGradient
  have hsub : Ioo (-L) L ⊆ Ioo (-K) K := Ioo_subset_Ioo (neg_le_neg hLK) hLK
  have hf0 : ∀ᵐ x ∂volume, x ∉ Ioo (-K) K → f x=0 := Eventually.of_forall fun x hx => by
    have he : x ∉ Ioo (-L) L := fun h => hx (hsub h)
    rcases not_and_or.mp (show ¬(-L < x ∧ x < L) from he) with h | h
    · exact g.val.value_eq_zero_left (le_of_not_gt h)
    · exact g.val.value_eq_zero_right (le_of_not_gt h)
  have hd0 : ∀ᵐ x ∂volume, x ∉ Ioo (-K) K → df x=0 := Eventually.of_forall fun x hx =>
    indicator_of_notMem (fun h => hx (hsub h)) _
  obtain ⟨k,hp,hq⟩ := exists_waveDirichletSection_of_weak_supported (hL.trans_le hLK)
    g.val.value_memLp g.val.zeroGradient_memLp g.val.weakDerivative hf0 hd0
  obtain ⟨hk1,hk2⟩ := k.integrals_of_ae hp hq W
  have hg := g.val.integrals_of_ae (EventuallyEq.rfl) (EventuallyEq.rfl) W
  have hMass : (∫ x, (k.value x)^2 ∂waveIntervalMeasure K)=1 :=
    hk1.trans (hg.1.symm.trans g.property)
  have hForm : waveIntervalRayleighForm W g.val = waveIntervalRayleighForm W k :=
    hg.2.trans hk2.symm
  change waveIntervalRayleighForm W g.val ≤ waveIntervalLambda K W
  rw [hForm]
  exact le_csSup (waveIntervalRayleigh_range_bddAbove hWm hWB)
    ⟨(⟨k,hMass⟩ : WaveDirichletTest K),rfl⟩

private theorem memLp_mul_bounded_left {f χ : ℝ → ℝ} (hf : MemLp f 2 volume)
    (hχ : Measurable χ) {C : ℝ} (hC : ∀ x, ‖χ x‖ ≤ C) :
    MemLp (fun x => χ x*f x) 2 volume := by
  refine hf.of_le_mul (c := C) (hχ.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  exact Eventually.of_forall fun x => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

/-- Multiplication by a smooth compact cutoff satisfies the weak
product rule and preserves L² membership of the value and gradient. -/
theorem weakSpatialDerivative_mul_smooth_compact {f df χ : ℝ → ℝ}
    (hf : MemLp f 2 volume) (hd : MemLp df 2 volume) (hWeak : IsWeakSpatialDerivative f df)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) :
    let u := fun x => χ x*f x
    let du := fun x => χ x*df x+deriv χ x*f x
    MemLp u 2 volume ∧ MemLp du 2 volume ∧ IsWeakSpatialDerivative u du := by
  dsimp only
  have hχd := hχ.continuous_deriv (by simp)
  obtain ⟨C,hC⟩ := hχc.exists_bound_of_continuous hχ.continuous
  obtain ⟨D,hD⟩ := hχc.deriv.exists_bound_of_continuous hχd
  have h1 := memLp_mul_bounded_left hf hχ.continuous.measurable hC
  have h2 := memLp_mul_bounded_left hd hχ.continuous.measurable hC
  have h3 := memLp_mul_bounded_left hf hχd.measurable hD
  refine ⟨h1,h2.add h3,?_⟩
  intro φ hφ hφc
  have hφd := hφ.continuous_deriv (by simp)
  have h := hWeak (fun x => χ x*φ x) (hχ.mul hφ) hφc.mul_left
  have he : deriv (fun x => χ x*φ x) = fun x => deriv χ x*φ x+χ x*deriv φ x := by
    funext x
    exact (((hχ.differentiable (by simp) x).hasDerivAt).fun_mul
      ((hφ.differentiable (by simp) x).hasDerivAt)).deriv
  rw [he] at h
  have hL : (fun x => f x*(deriv χ x*φ x+χ x*deriv φ x)) =
      fun x => (deriv χ x*f x)*φ x+(χ x*f x)*deriv φ x := by
    funext x
    ring
  have hR : (fun x => df x*(χ x*φ x)) = fun x => (χ x*df x)*φ x := by
    funext x
    ring
  have hR' : (fun x => (χ x*df x+deriv χ x*f x)*φ x) =
      fun x => (χ x*df x)*φ x+(deriv χ x*f x)*φ x := by
    funext x
    ring
  have i1 := memLp_mul_smoothTest_integrable h1 hφd hφc.deriv
  have i2 := memLp_mul_smoothTest_integrable h2 hφ.continuous hφc
  have i3 := memLp_mul_smoothTest_integrable h3 hφ.continuous hφc
  rw [hL,hR,integral_add i3 i1] at h
  rw [hR',integral_add i2 i3]
  linarith

private noncomputable def rayleighCutoff (n : ℕ) : ℝ → ℝ :=
  waveCutoffProfile ((n : ℝ)+1)

private noncomputable def rayleighCutoffRadius (n : ℕ) : ℝ :=
  2*((n : ℝ)+2)+1

private theorem rayleighCutoffRadius_pos (n : ℕ) : 0 < rayleighCutoffRadius n := by
  unfold rayleighCutoffRadius
  positivity

private theorem rayleighCutoff_tsupport (n : ℕ) :
    tsupport (rayleighCutoff n) ⊆ Icc (-(2*((n : ℝ)+2))) (2*((n : ℝ)+2)) := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  by_contra! hh
  have h : 2*((n : ℝ)+2) < |x| := lt_of_not_ge fun h => hh (abs_le.mp h)
  apply hx
  unfold rayleighCutoff
  exact waveCutoffProfile_zero_outside (by positivity) x (by linarith)

private theorem rayleighCutoff_compact (n : ℕ) : HasCompactSupport (rayleighCutoff n) :=
  isCompact_Icc.of_isClosed_subset isClosed_closure (rayleighCutoff_tsupport n)

private theorem rayleighCutoff_supported (n : ℕ) :
    tsupport (rayleighCutoff n) ⊆ Ioo (-rayleighCutoffRadius n) (rayleighCutoffRadius n) := by
  intro x hx
  have h := rayleighCutoff_tsupport n hx
  exact ⟨by dsimp [rayleighCutoffRadius]; linarith [h.1],
    by dsimp [rayleighCutoffRadius]; linarith [h.2]⟩

private theorem rayleighCutoff_abs_le_one (n : ℕ) (x : ℝ) : |rayleighCutoff n x| ≤ 1 := by
  have h := waveCutoffProfile_bounds ((n : ℝ)+1) x
  simpa only [rayleighCutoff,abs_of_nonneg h.1] using h.2

private theorem rayleighCutoff_eventually_one (x : ℝ) :
    ∀ᶠ n : ℕ in atTop, rayleighCutoff n x = 1 ∧ deriv (rayleighCutoff n) x=0 := by
  have h : Tendsto (fun n : ℕ => (n : ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually (eventually_gt_atTop |x|)] with n hn
  have hR : 0 < (n : ℝ)+1 := by positivity
  have hr : x ∈ Ioo (-((n : ℝ)+1)) ((n : ℝ)+1) := abs_lt.mp hn
  refine ⟨waveCutoffProfile_one_on_cone hR (Ioo_subset_Icc_self hr),?_⟩
  have he : rayleighCutoff n =ᶠ[𝓝 x] (fun _ => 1) := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with y hy
    exact waveCutoffProfile_one_on_cone hR (Ioo_subset_Icc_self hy)
  exact ((hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq he).deriv

private theorem rayleighCutoff_derivative_uniform_bound :
    ∃ C ≥ (0 : ℝ), ∀ n : ℕ, ∀ x : ℝ, |deriv (rayleighCutoff n) x| ≤ C := by
  let b := (waveCutoffBump : ℝ → ℝ)
  have hb : ContDiff ℝ ∞ b := waveCutoffBump.contDiff
  have hbc : HasCompactSupport b := waveCutoffBump.hasCompactSupport
  obtain ⟨C,hC⟩ := hbc.deriv.exists_bound_of_continuous (hb.continuous_deriv (by simp))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine ⟨C,hC0,fun n x => ?_⟩
  let a := (n : ℝ)+2
  have ha : 0 < a := by dsimp [a]; positivity
  have ha1 : 1 ≤ a := by dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have he : rayleighCutoff n = fun y => b (y/a) := by
    funext y
    unfold rayleighCutoff waveCutoffProfile
    have he : (n : ℝ)+1+1=a := by dsimp [a]; ring
    rw [he]
  have hd := ((hb.differentiable (by simp) (x/a)).hasDerivAt).comp x
    ((hasDerivAt_id x).div_const a)
  rw [he]
  have hd' : deriv (fun y => b (y/a)) x = deriv b (x/a)*(1/a) := hd.deriv
  rw [hd',abs_mul,abs_of_nonneg (one_div_nonneg.mpr ha.le)]
  exact mul_le_of_le_one_right (abs_nonneg _) ((div_le_one₀ ha).mpr ha1) |>.trans
    (by simpa only [Real.norm_eq_abs] using hC (x/a))

private noncomputable def rayleighCutoffValue (n : ℕ) (g : SpatialTest) (x : ℝ) : ℝ :=
  rayleighCutoff n x*g.value x

private noncomputable def rayleighCutoffGradient (n : ℕ) (g : SpatialTest) (x : ℝ) : ℝ :=
  rayleighCutoff n x*g.derivative x+deriv (rayleighCutoff n) x*g.value x

private theorem rayleighCutoff_weak_data (n : ℕ) (g : SpatialTest) :
    MemLp (rayleighCutoffValue n g) 2 volume ∧ MemLp (rayleighCutoffGradient n g) 2 volume ∧
      IsWeakSpatialDerivative (rayleighCutoffValue n g) (rayleighCutoffGradient n g) :=
  weakSpatialDerivative_mul_smooth_compact g.value_memLp g.derivative_memLp g.weakDerivative
    (waveCutoffProfile_smooth _) (rayleighCutoff_compact n)

private theorem exists_waveDirichletSection_of_cutoff (n : ℕ) (g : SpatialTest) :
    ∃ u : WaveDirichletSection (rayleighCutoffRadius n),
      u.value =ᵐ[volume] rayleighCutoffValue n g ∧
        u.zeroGradient =ᵐ[volume] rayleighCutoffGradient n g := by
  obtain ⟨hu,hdu,hw⟩ := rayleighCutoff_weak_data n g
  apply exists_waveDirichletSection_of_weak_supported (rayleighCutoffRadius_pos n) hu hdu hw
  · refine Eventually.of_forall fun x hx => ?_
    have hχ : rayleighCutoff n x=0 := by
      by_contra! h
      exact hx (rayleighCutoff_supported n (subset_tsupport _ h))
    simp only [rayleighCutoffValue,hχ,zero_mul]
  · refine Eventually.of_forall fun x hx => ?_
    have hχ : rayleighCutoff n x=0 := by
      by_contra! h
      exact hx (rayleighCutoff_supported n (subset_tsupport _ h))
    have hχ' : deriv (rayleighCutoff n) x=0 := by
      by_contra! h
      exact hx (rayleighCutoff_supported n (support_deriv_subset h))
    simp only [rayleighCutoffGradient,hχ,hχ',zero_mul,zero_add]

private theorem rayleighCutoff_weighted_sq_tendsto {B : ℝ} {W : ℝ → ℝ}
    (hWm : Measurable W) (hWB : ∀ x, |W x| ≤ B) (g : SpatialTest) :
    Tendsto (fun n => ∫ x, W x*(rayleighCutoffValue n g x)^2) atTop
      (𝓝 (∫ x, W x*(g.value x)^2)) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hWB 0)
  refine tendsto_integral_of_dominated_convergence (μ := (volume : Measure ℝ))
    (fun x => B*(g.value x)^2) ?_ (g.value_memLp.integrable_sq.const_mul B) ?_ ?_
  · intro n
    exact hWm.aestronglyMeasurable.mul ((rayleighCutoff_weak_data n g).1.integrable_sq.aestronglyMeasurable)
  · intro n
    refine Eventually.of_forall fun x => ?_
    have hc : (rayleighCutoff n x)^2 ≤ 1 := by
      simpa only [sq_abs,one_pow] using
        pow_le_pow_left₀ (abs_nonneg _) (rayleighCutoff_abs_le_one n x) 2
    have hF : (rayleighCutoffValue n g x)^2 ≤ (g.value x)^2 := by
      rw [rayleighCutoffValue,mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) hc
    change ‖W x*(rayleighCutoffValue n g x)^2‖ ≤ B*(g.value x)^2
    simp only [norm_mul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (rayleighCutoffValue n g x))]
    exact mul_le_mul (hWB x) hF (sq_nonneg _) hB
  · refine Eventually.of_forall fun x => ?_
    apply tendsto_const_nhds.congr'
    filter_upwards [rayleighCutoff_eventually_one x] with n hn
    simp only [rayleighCutoffValue,hn.1,one_mul]

private theorem rayleighCutoff_gradient_sq_tendsto (g : SpatialTest) :
    Tendsto (fun n => ∫ x, (rayleighCutoffGradient n g x)^2) atTop
      (𝓝 (∫ x, (g.derivative x)^2)) := by
  obtain ⟨C,hC,hcd⟩ := rayleighCutoff_derivative_uniform_bound
  refine tendsto_integral_of_dominated_convergence (μ := (volume : Measure ℝ))
    (fun x => 2*(g.derivative x)^2+(2*C^2)*(g.value x)^2)
    (fun n => (rayleighCutoff_weak_data n g).2.1.integrable_sq.aestronglyMeasurable)
    ((g.derivative_memLp.integrable_sq.const_mul 2).add
      (g.value_memLp.integrable_sq.const_mul (2*C^2))) ?_ ?_
  · intro n
    refine Eventually.of_forall fun x => ?_
    have h1 : |rayleighCutoff n x*g.derivative x| ≤ |g.derivative x| := by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (rayleighCutoff_abs_le_one n x)
    have h2 : |deriv (rayleighCutoff n) x*g.value x| ≤ C*|g.value x| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hcd n x) (abs_nonneg _)
    have h3 : |rayleighCutoffGradient n g x| ≤ |g.derivative x|+C*|g.value x| :=
      (abs_add_le _ _).trans (add_le_add h1 h2)
    change ‖(rayleighCutoffGradient n g x)^2‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    calc
      _ ≤ (|g.derivative x|+C*|g.value x|)^2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h3 2
      _ ≤ 2*|g.derivative x|^2+2*(C*|g.value x|)^2 := by
        nlinarith [sq_nonneg (|g.derivative x|-C*|g.value x|)]
      _ = _ := by rw [mul_pow,sq_abs,sq_abs]; ring
  · refine Eventually.of_forall fun x => ?_
    apply tendsto_const_nhds.congr'
    filter_upwards [rayleighCutoff_eventually_one x] with n hn
    simp only [rayleighCutoffGradient,hn.1,hn.2,one_mul,zero_mul,add_zero]

/-- Exhausting the line by open Dirichlet intervals recovers the
whole-line Rayleigh value. The recovery uses smooth cutoffs of the
existing weak Sobolev tests, without a mollification premise. -/
theorem waveIntervalLambda_tendsto_spatialLambda {B : ℝ} {W : ℝ → ℝ}
    (hWm : Measurable W) (hWB : ∀ x, |W x| ≤ B) :
    Tendsto (fun L : ℝ => waveIntervalLambda L W) atTop (𝓝 (spatialLambda W)) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    have : Nonempty SpatialTest := spatialTest_nonempty
    obtain ⟨v,⟨g,rfl⟩,hg⟩ := exists_lt_of_lt_csSup
      (Set.range_nonempty (fun g : SpatialTest =>
        SWEExactMomentsR4.Variational.form volume g.value g.kinetic W)) ha
    let M (n : ℕ) := ∫ x, (rayleighCutoffValue n g x)^2
    let J (n : ℕ) := (∫ x, W x*(rayleighCutoffValue n g x)^2) -
      ∫ x, (rayleighCutoffGradient n g x)^2
    have hMass : Tendsto M atTop (𝓝 1) := by
      have h := rayleighCutoff_weighted_sq_tendsto (W := fun _ => 1) (B := 1)
        measurable_const (by simp) g
      simpa only [M,one_mul,g.normalized] using h
    have hForm : Tendsto J atTop
        (𝓝 (SWEExactMomentsR4.Variational.form volume g.value g.kinetic W)) :=
      (rayleighCutoff_weighted_sq_tendsto hWm hWB g).sub (rayleighCutoff_gradient_sq_tendsto g)
    have h := hForm.sub (hMass.const_mul a)
    simp only [mul_one] at h
    obtain ⟨n,hn⟩ := (h.eventually (Ioi_mem_nhds (sub_pos.mpr hg))).exists
    have hn' : a*M n < J n := sub_pos.mp hn
    obtain ⟨u,hu,hdu⟩ := exists_waveDirichletSection_of_cutoff n g
    obtain ⟨hM,hJ⟩ := u.integrals_of_ae hu hdu W
    have hUpper := waveIntervalRayleighForm_le_lambda_mul_sq hWm hWB u
    rw [hM,hJ] at hUpper
    have hUP : J n ≤ waveIntervalLambda (rayleighCutoffRadius n) W*M n := hUpper
    have hb : a < waveIntervalLambda (rayleighCutoffRadius n) W := by
      by_contra! he
      have hm0 : 0 ≤ M n := integral_nonneg fun x => sq_nonneg _
      exact (not_le_of_gt hn') (hUP.trans (mul_le_mul_of_nonneg_right he hm0))
    filter_upwards [eventually_ge_atTop (rayleighCutoffRadius n)] with L hL
    exact hb.trans_le (waveIntervalLambda_mono (rayleighCutoffRadius_pos n) hL hWm hWB)
  · intro b hb
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    exact (waveIntervalLambda_le_spatialLambda hL hWm hWB).trans_lt hb

end SWEColored
