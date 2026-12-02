module

public import SWEExactMomentsR6.DeterministicWaveIntervalAttainment
import Mathlib.Analysis.Calculus.LocalExtr.Basic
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

private theorem interval_section_cross_integrable {L : ℝ} (g h : WaveDirichletSection L) :
    Integrable (fun x => g.value x*h.value x) (waveIntervalMeasure L) := by
  have hg : MemLp g.value 2 (waveIntervalMeasure L) := g.value_memLp.restrict _
  have hh : MemLp h.value 2 (waveIntervalMeasure L) := h.value_memLp.restrict _
  exact memLp_one_iff_integrable.mp (hg.fun_mul hh)

private theorem interval_weighted_cross_integrable {L B : ℝ} {W : ℝ → ℝ}
    (hm : Measurable W) (hB : ∀ x, |W x| ≤ B) (g h : WaveDirichletSection L) :
    Integrable (fun x => W x*(g.value x*h.value x)) (waveIntervalMeasure L) := by
  have hI := interval_section_cross_integrable g h
  apply (hI.norm.const_mul B).mono'
    (hm.mul (g.continuous_value.measurable.mul h.continuous_value.measurable)).aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    simp only [Pi.mul_apply,norm_mul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hB x) (mul_nonneg (abs_nonneg _) (abs_nonneg _))

private theorem interval_variation_value {L : ℝ} (g h : WaveDirichletSection L) (t x : ℝ) :
    (g.add (h.smul t)).value x = g.value x+t*h.value x := by
  rw [WaveDirichletSection.value_add,WaveDirichletSection.value_smul]

private theorem interval_variation_potential {L B : ℝ} {W : ℝ → ℝ}
    (hm : Measurable W) (hW : ∀ x, |W x| ≤ B) (g h : WaveDirichletSection L) (t : ℝ) :
    (∫ x, W x*((g.add (h.smul t)).value x)^2 ∂waveIntervalMeasure L) =
      (∫ x, W x*(g.value x)^2 ∂waveIntervalMeasure L) +
      (2*t)*(∫ x, W x*(g.value x*h.value x) ∂waveIntervalMeasure L) +
      t^2*(∫ x, W x*(h.value x)^2 ∂waveIntervalMeasure L) := by
  have hi := (waveIntervalRayleighForm_integrable hm hW g).1
  have hj := (interval_weighted_cross_integrable hm hW g h).const_mul (2*t)
  have hk := ((waveIntervalRayleighForm_integrable hm hW h).1).const_mul (t^2)
  have he : (fun x => W x*((g.add (h.smul t)).value x)^2) =
      fun x => W x*(g.value x)^2+(2*t)*(W x*(g.value x*h.value x))+t^2*(W x*(h.value x)^2) := by
    funext x
    rw [interval_variation_value]
    ring
  have hsum : Integrable (fun x => W x*(g.value x)^2+(2*t)*(W x*(g.value x*h.value x)))
      (waveIntervalMeasure L) := hi.add hj
  rw [he,integral_add hsum hk,integral_add hi hj,integral_const_mul,integral_const_mul]

private theorem interval_variation_kinetic {L : ℝ} (g h : WaveDirichletSection L) (t : ℝ) :
    ‖(g.add (h.smul t)).gradient‖^2 =
      ‖g.gradient‖^2+(2*t)*
        (∫ x, g.gradient x*h.gradient x ∂waveIntervalMeasure L) +
        t^2*‖h.gradient‖^2 := by
  change ‖g.gradient+t • h.gradient‖^2 = _
  have hi : inner ℝ g.gradient h.gradient =
      (∫ x, g.gradient x*h.gradient x ∂waveIntervalMeasure L) := by
    rw [MeasureTheory.L2.inner_def]
    simp [mul_comm]
  rw [← hi,← real_inner_self_eq_norm_sq]
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm g.gradient h.gradient,real_inner_self_eq_norm_sq]
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  ring

private theorem quadratic_linear_eq_zero {a b : ℝ} (h : ∀ t : ℝ, (2*t)*a+t^2*b ≤ 0) :
    a = 0 := by
  have hm : IsLocalMax (fun t : ℝ => (2*t)*a+t^2*b) 0 := by
    refine Eventually.of_forall fun t => ?_
    simpa only [mul_zero,zero_mul,zero_pow (by norm_num : 2 ≠ 0),add_zero] using h t
  have h0 : HasDerivAt (fun t : ℝ => t^2) 0 0 := by
    have h := (hasDerivAt_id (0 : ℝ)).pow 2
    have he : (id : ℝ → ℝ)^2 = fun t => t^2 := rfl
    rw [he] at h
    simpa using h
  have hd : HasDerivAt (fun t : ℝ => (2*t)*a+t^2*b) (2*a) 0 := by
    simpa only [id_eq,mul_one,zero_mul,add_zero] using
      (((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const a).fun_add (h0.mul_const b)
  linarith [hm.deriv_eq_zero,hd.deriv]

private theorem interval_shifted_form_eq {L B : ℝ} {W : ℝ → ℝ}
    (hm : Measurable W) (hW : ∀ x, |W x| ≤ B) (a : ℝ) (g : WaveDirichletSection L) :
    (∫ x, (W x-a)*(g.value x)^2 ∂waveIntervalMeasure L)-‖g.gradient‖^2 =
      waveIntervalRayleighForm W g-a*(∫ x, (g.value x)^2 ∂waveIntervalMeasure L) := by
  have hi : Integrable (fun x => (g.value x)^2) (waveIntervalMeasure L) :=
    g.value_memLp.integrable_sq.restrict
  simp_rw [sub_mul]
  rw [integral_sub (waveIntervalRayleighForm_integrable hm hW g).1 (hi.const_mul a),
    integral_const_mul,waveIntervalGradient_norm_sq]
  unfold waveIntervalRayleighForm
  ring

/-- Every normalized interval maximizer satisfies the weak
Euler–Lagrange equation against every Dirichlet section. -/
theorem waveIntervalMaximizer_eulerLagrange {L B : ℝ} {W : ℝ → ℝ}
    (hm : Measurable W) (hW : ∀ x, |W x| ≤ B) (g : WaveDirichletSection L)
    (hn : (∫ x, (g.value x)^2 ∂waveIntervalMeasure L) = 1)
    (hMax : waveIntervalRayleighForm W g = waveIntervalLambda L W)
    (h : WaveDirichletSection L) :
    (∫ x, W x*(g.value x*h.value x) ∂waveIntervalMeasure L) -
      (∫ x, g.gradient x*h.gradient x ∂waveIntervalMeasure L) =
      waveIntervalLambda L W*(∫ x, g.value x*h.value x ∂waveIntervalMeasure L) := by
  let a := waveIntervalLambda L W
  let U (x : ℝ) := W x-a
  have hU : Measurable U := hm.sub measurable_const
  have hUb (x : ℝ) : |U x| ≤ B+|a| := (abs_sub _ _).trans (add_le_add (hW x) le_rfl)
  let Q (k : WaveDirichletSection L) :=
    (∫ x, U x*(k.value x)^2 ∂waveIntervalMeasure L)-‖k.gradient‖^2
  have hQ (k : WaveDirichletSection L) : Q k ≤ 0 := by
    unfold Q U
    rw [interval_shifted_form_eq hm hW a k,sub_nonpos]
    exact waveIntervalRayleighForm_le_lambda_mul_sq hm hW k
  have hQg : Q g = 0 := by
    unfold Q U
    rw [interval_shifted_form_eq hm hW a g,hn,mul_one,hMax]
    exact sub_self _
  let A := (∫ x, U x*(g.value x*h.value x) ∂waveIntervalMeasure L) -
    (∫ x, g.gradient x*h.gradient x ∂waveIntervalMeasure L)
  have hquad (t : ℝ) : (2*t)*A+t^2*Q h ≤ 0 := by
    have ht := hQ (g.add (h.smul t))
    have he : Q (g.add (h.smul t)) = Q g+(2*t)*A+t^2*Q h := by
      unfold Q A
      rw [interval_variation_potential hU hUb,interval_variation_kinetic]
      ring
    rw [he,hQg,zero_add] at ht
    exact ht
  have haz := quadratic_linear_eq_zero hquad
  unfold A U at haz
  simp_rw [sub_mul] at haz
  rw [integral_sub (interval_weighted_cross_integrable hm hW g h)
    ((interval_section_cross_integrable g h).const_mul a),integral_const_mul] at haz
  linarith

private theorem continuous_integrable_waveInterval {L : ℝ} {f : ℝ → ℝ}
    (hf : Continuous f) : Integrable f (waveIntervalMeasure L) :=
  (hf.continuousOn.integrableOn_compact (μ := volume) (isCompact_Icc (a := -L) (b := L))).mono_set
    Ioo_subset_Icc_self

private theorem continuous_memLp_waveInterval {L : ℝ} {f : ℝ → ℝ} (hf : Continuous f) :
    MemLp f 2 (waveIntervalMeasure L) :=
  (memLp_two_iff_integrable_sq hf.measurable.aestronglyMeasurable).mpr
    (continuous_integrable_waveInterval (hf.pow 2))

private theorem integral_primitive_mul_dirichlet {L : ℝ} {A : ℝ → ℝ} (hA : Continuous A)
    (h : WaveDirichletSection L) :
    let P := fun x => ∫ y in (-L)..x, A y
    (∫ x, A x*h.value x ∂waveIntervalMeasure L) =
      -(∫ x, P x*h.gradient x ∂waveIntervalMeasure L) := by
  dsimp only
  let μ := waveIntervalMeasure L
  let P (x : ℝ) := ∫ y in (-L)..x, A y
  let S : Set (ℝ × ℝ) := {q | q.1 ≤ q.2}
  let F (y x : ℝ) := S.indicator (fun q => h.gradient q.1*A q.2) (y,x)
  have hPc : Continuous P :=
    intervalIntegral.continuous_primitive (fun y z => hA.intervalIntegrable y z) _
  have hAi : Integrable A μ := continuous_integrable_waveInterval hA
  have hF : Integrable (Function.uncurry F) (μ.prod μ) :=
    (h.gradient_integrable.mul_prod hAi).indicator (measurableSet_le measurable_fst measurable_snd)
  have hx (x : ℝ) : (∫ y, F y x ∂μ) = A x*h.value x := by
    have he : (fun y => F y x) = (Iic x).indicator (fun y => h.gradient y*A x) := by
      funext y
      by_cases hy : y ≤ x <;> simp [F,S,indicator_apply,hy]
    rw [he,integral_indicator measurableSet_Iic,integral_mul_const,mul_comm]
    rfl
  have hy : ∀ᵐ y ∂μ, (∫ x, F y x ∂μ) = h.gradient y*(P L-P y) := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo (-L) L) measurableSet_Ioo] with y hy
    have he : (fun x => F y x) = (Ici y).indicator (fun x => h.gradient y*A x) := by
      funext x
      by_cases hx' : y ≤ x <;> simp [F,S,indicator_apply,hx']
    have hs : Ici y ∩ Ioo (-L) L = Ico y L := by
      ext x
      exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hy.1.trans_le h.1,h.2⟩⟩
    rw [he,integral_indicator measurableSet_Ici,integral_const_mul]
    congr 1
    change (∫ x in Ici y, A x ∂(volume : Measure ℝ).restrict (Ioo (-L) L)) = _
    rw [Measure.restrict_restrict measurableSet_Ici,hs,integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hy.2.le]
    exact (intervalIntegral.integral_interval_sub_left
      (hA.intervalIntegrable (-L) L) (hA.intervalIntegrable (-L) y)).symm
  have hswap := integral_integral_swap hF
  simp_rw [hx] at hswap
  rw [integral_congr_ae hy] at hswap
  have hi : Integrable (fun y => P y*h.gradient y) μ :=
    memLp_one_iff_integrable.mp ((continuous_memLp_waveInterval hPc).fun_mul (Lp.memLp h.gradient))
  have he : (fun y => h.gradient y*(P L-P y)) =
      fun y => P L*h.gradient y-P y*h.gradient y := by
    funext y
    ring
  rw [he,integral_sub (h.gradient_integrable.const_mul _) hi,integral_const_mul,h.integral_zero,
    mul_zero,zero_sub] at hswap
  exact hswap.symm

private theorem waveInterval_eq_const_of_meanZero_pairings {L : ℝ} (hL : 0 < L)
    {r : ℝ → ℝ} (hr : MemLp r 2 (waveIntervalMeasure L))
    (h : ∀ k : WaveDirichletSection L,
      (∫ x, r x*k.gradient x ∂waveIntervalMeasure L) = 0) :
    ∃ c : ℝ, r =ᵐ[waveIntervalMeasure L] fun _ => c := by
  let μ := waveIntervalMeasure L
  let M := μ.real univ
  have hM : 0 < M := by
    change 0 < ((volume : Measure ℝ).restrict (Ioo (-L) L)).real univ
    rw [Measure.real,Measure.restrict_apply_univ,Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith : 0 ≤ L-(-L))]
    linarith
  let c := (∫ x, r x ∂μ)/M
  let d (x : ℝ) := r x-c
  have hdl : MemLp d 2 μ := hr.sub (memLp_const c)
  let p := hdl.toLp d
  have he : p =ᵐ[μ] d := hdl.coeFn_toLp
  have hMean : (∫ x, p x ∂μ) = 0 := by
    rw [integral_congr_ae he]
    unfold d
    rw [integral_sub (hr.integrable (by norm_num)) (integrable_const c),integral_const,smul_eq_mul]
    change (∫ x, r x ∂μ)-M*c=0
    dsimp [c]
    field_simp
    ring
  let k : WaveDirichletSection L := ⟨p,hMean⟩
  have hrk : Integrable (fun x => r x*p x) μ :=
    memLp_one_iff_integrable.mp (hr.fun_mul (Lp.memLp p))
  have hI : (∫ x, (d x)^2 ∂μ) = 0 := by
    have he' : (fun x => (d x)^2) =ᵐ[μ] fun x => r x*p x-c*p x :=
      he.mono fun x hx => by
        change (d x)^2 = r x*p x-c*p x
        rw [hx]
        dsimp [d]
        ring
    rw [integral_congr_ae he',integral_sub hrk
      (((Lp.memLp p).integrable (by norm_num)).const_mul _),integral_const_mul,hMean,mul_zero,sub_zero]
    exact h k
  have hz := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (d x)) hdl.integrable_sq).1 hI
  refine ⟨c,hz.mono ?_⟩
  intro x hx
  have hd : d x = 0 := by
    by_contra hn
    exact (pow_ne_zero 2 hn) hx
  exact sub_eq_zero.mp hd

private theorem hasDerivAt_continuous_primitive {f : ℝ → ℝ} (hf : Continuous f) (a x : ℝ) :
    HasDerivAt (fun z => ∫ y in a..z, f y) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable a x)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

private theorem intervalIntegral_eq_waveInterval {L x : ℝ} {f : ℝ → ℝ}
    (hx : x ∈ Icc (-L) L) :
    (∫ y in (-L)..x, f y ∂waveIntervalMeasure L) = ∫ y in (-L)..x, f y := by
  rw [intervalIntegral.integral_of_le hx.1,intervalIntegral.integral_of_le hx.1]
  change (∫ y in Ioc (-L) x, f y ∂(volume : Measure ℝ).restrict (Ioo (-L) L)) = _
  rw [Measure.restrict_restrict measurableSet_Ioc]
  rcases hx.2.lt_or_eq with hlt | rfl
  · have he : Ioc (-L) x ⊆ Ioo (-L) L := fun y hy => ⟨hy.1,hy.2.trans_lt hlt⟩
    rw [inter_eq_left.mpr he]
  · rw [inter_eq_right.mpr (show Ioo (-x) x ⊆ Ioc (-x) x from Ioo_subset_Ioc_self)]
    exact integral_Ioc_eq_integral_Ioo.symm

/-- Interval integrals from the left endpoint to a point of the
closed interval are unchanged by restriction to the open interval. -/
theorem waveIntervalMeasure_intervalIntegral {L x : ℝ} {f : ℝ → ℝ}
    (hx : x ∈ Icc (-L) L) :
    (∫ y in (-L)..x, f y ∂waveIntervalMeasure L) = ∫ y in (-L)..x, f y :=
  intervalIntegral_eq_waveInterval hx

/-- Every normalized interval maximizer has a C² extension of its
closed-interval values. Its classical derivative represents the
interval gradient and the extension satisfies the eigenfunction
equation on the closed interval. -/
theorem waveIntervalMaximizer_exists_contDiff_extension {L B : ℝ} (hL : 0 < L)
    {W : ℝ → ℝ} (hWc : Continuous W) (hW : ∀ x, |W x| ≤ B)
    (g : WaveDirichletSection L)
    (hn : (∫ x, (g.value x)^2 ∂waveIntervalMeasure L) = 1)
    (hMax : waveIntervalRayleighForm W g = waveIntervalLambda L W) :
    ∃ u : ℝ → ℝ, ContDiff ℝ 2 u ∧ EqOn u g.value (Icc (-L) L) ∧
      (g.gradient =ᵐ[waveIntervalMeasure L] deriv u) ∧
      ∀ x ∈ Icc (-L) L,
        HasDerivAt (deriv u) ((waveIntervalLambda L W-W x)*u x) x := by
  let μ := waveIntervalMeasure L
  let a := waveIntervalLambda L W
  let A (x : ℝ) := (a-W x)*g.value x
  let P (x : ℝ) := ∫ y in (-L)..x, A y
  have hA : Continuous A := (continuous_const.sub hWc).mul g.continuous_value
  have hP (x : ℝ) : HasDerivAt P (A x) x := hasDerivAt_continuous_primitive hA (-L) x
  have hPc : Continuous P := continuous_iff_continuousAt.mpr fun x => (hP x).continuousAt
  have hPl : MemLp P 2 μ := continuous_memLp_waveInterval hPc
  have horth (h : WaveDirichletSection L) : (∫ x, (g.gradient x-P x)*h.gradient x ∂μ) = 0 := by
    have hE := waveIntervalMaximizer_eulerLagrange hWc.measurable hW g hn hMax h
    have hParts := integral_primitive_mul_dirichlet hA h
    change (∫ x, A x*h.value x ∂μ) = -(∫ x, P x*h.gradient x ∂μ) at hParts
    have hAe : (fun x => A x*h.value x) =
        fun x => a*(g.value x*h.value x)-W x*(g.value x*h.value x) := by
      funext x
      dsimp [A]
      ring
    rw [hAe,integral_sub ((interval_section_cross_integrable g h).const_mul _)
      (interval_weighted_cross_integrable hWc.measurable hW g h),integral_const_mul] at hParts
    have hi : Integrable (fun x => g.gradient x*h.gradient x) μ :=
      memLp_one_iff_integrable.mp ((Lp.memLp g.gradient).fun_mul (Lp.memLp h.gradient))
    have hj : Integrable (fun x => P x*h.gradient x) μ :=
      memLp_one_iff_integrable.mp (hPl.fun_mul (Lp.memLp h.gradient))
    simp_rw [sub_mul]
    rw [integral_sub hi hj]
    change _ = a*(∫ x, g.value x*h.value x ∂μ) at hE
    linarith
  have hr : MemLp (fun x => g.gradient x-P x) 2 μ := (Lp.memLp g.gradient).sub hPl
  obtain ⟨c,hc⟩ := waveInterval_eq_const_of_meanZero_pairings hL hr horth
  let p (x : ℝ) := P x+c
  let u (x : ℝ) := ∫ y in (-L)..x, p y
  have hpc : Continuous p := hPc.add continuous_const
  have hpd (x : ℝ) : HasDerivAt p (A x) x := (hP x).add_const c
  have hud (x : ℝ) : HasDerivAt u (p x) x := hasDerivAt_continuous_primitive hpc (-L) x
  have he : deriv u = p := funext fun x => (hud x).deriv
  have hpC1 : ContDiff ℝ 1 p :=
    contDiff_one_iff_deriv.mpr ⟨fun x => (hpd x).differentiableAt, by
      rw [show deriv p = A from funext fun x => (hpd x).deriv]
      exact hA⟩
  have huC2 : ContDiff ℝ 2 u := by
    apply (contDiff_succ_iff_deriv (n := 1)).mpr
    exact ⟨fun x => (hud x).differentiableAt,by simp,he.symm ▸ hpC1⟩
  have hp : g.gradient =ᵐ[μ] p := hc.mono fun x hx => by
    change g.gradient x-P x=c at hx
    change g.gradient x=P x+c
    linarith
  have hEq : EqOn u g.value (Icc (-L) L) := by
    intro x hx
    rw [g.value_eq_primitive,
      intervalIntegral.integral_congr_ae (hp.mono fun _ hy _ => hy),
      intervalIntegral_eq_waveInterval hx]
  refine ⟨u,huC2,hEq,?_,?_⟩
  · rw [he]
    exact hp
  · intro x hx
    rw [he,hEq hx]
    exact hpd x

end SWEColored
