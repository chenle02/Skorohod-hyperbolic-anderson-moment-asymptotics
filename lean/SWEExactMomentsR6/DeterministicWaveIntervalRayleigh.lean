module

public import SWEExactMomentsR6.DeterministicWaveConeComparison
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-!
Unqualified numbered references are to the deterministic wave note, arXiv:2611.38873v1.
-/

@[expose] public section
set_option autoImplicit false

open MeasureTheory Set Filter SWER6Amplitude
open scoped Topology ENNReal ContDiff

namespace SWEColored

/-- Lebesgue measure on the open Dirichlet interval. -/
noncomputable def waveIntervalMeasure (L : ℝ) : Measure ℝ :=
  (volume : Measure ℝ).restrict (Ioo (-L) L)

instance waveIntervalMeasure_isFinite (L : ℝ) : IsFiniteMeasure (waveIntervalMeasure L) :=
  isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne

instance waveIntervalMeasure_nullSingleton (L : ℝ) : NullSingletonClass (waveIntervalMeasure L) := by
  unfold waveIntervalMeasure
  infer_instance

/-- The one-dimensional Dirichlet Sobolev representation. The function
is recovered as the primitive of its L² derivative, with zero trace at
both ends imposed by the base point and the zero integral. -/
structure WaveDirichletSection (L : ℝ) where
  gradient : Lp ℝ 2 (waveIntervalMeasure L)
  integral_zero : (∫ y, gradient y ∂waveIntervalMeasure L) = 0

/-- The continuous primitive, already extended by zero off the interval. -/
noncomputable def WaveDirichletSection.value {L : ℝ} (g : WaveDirichletSection L) (x : ℝ) : ℝ :=
  ∫ y in Iic x, g.gradient y ∂waveIntervalMeasure L

/-- The interval gradient extended by zero. -/
noncomputable def WaveDirichletSection.zeroGradient {L : ℝ} (g : WaveDirichletSection L) : ℝ → ℝ :=
  (Ioo (-L) L).indicator g.gradient

theorem WaveDirichletSection.gradient_integrable {L : ℝ} (g : WaveDirichletSection L) :
    Integrable g.gradient (waveIntervalMeasure L) :=
  (Lp.memLp g.gradient).integrable (by norm_num)

private theorem waveIntervalMeasure_restrict_left {L x : ℝ} (hx : x ≤ -L) :
    (waveIntervalMeasure L).restrict (Iic x) = 0 := by
  rw [waveIntervalMeasure,Measure.restrict_restrict measurableSet_Iic]
  have he : Iic x ∩ Ioo (-L) L = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy =>
    (not_lt_of_ge (hy.1.trans hx)) hy.2.1
  rw [he,Measure.restrict_empty]

private theorem waveIntervalMeasure_restrict_right {L x : ℝ} (hx : L ≤ x) :
    (waveIntervalMeasure L).restrict (Iic x) = waveIntervalMeasure L := by
  unfold waveIntervalMeasure
  rw [Measure.restrict_restrict measurableSet_Iic,inter_eq_right.mpr]
  exact fun y hy => hy.2.le.trans hx

theorem WaveDirichletSection.value_eq_zero_left {L x : ℝ} (g : WaveDirichletSection L)
    (hx : x ≤ -L) : g.value x = 0 := by
  unfold WaveDirichletSection.value
  rw [waveIntervalMeasure_restrict_left hx,integral_zero_measure]

theorem WaveDirichletSection.value_eq_zero_right {L x : ℝ} (g : WaveDirichletSection L)
    (hx : L ≤ x) : g.value x = 0 := by
  unfold WaveDirichletSection.value
  rw [waveIntervalMeasure_restrict_right hx,g.integral_zero]

theorem WaveDirichletSection.value_eq_primitive {L : ℝ} (g : WaveDirichletSection L)
    (x : ℝ) : g.value x = ∫ y in (-L)..x, g.gradient y ∂waveIntervalMeasure L := by
  by_cases hx : -L ≤ x
  · rw [intervalIntegral.integral_of_le hx]
    unfold WaveDirichletSection.value waveIntervalMeasure
    rw [Measure.restrict_restrict measurableSet_Iic,Measure.restrict_restrict measurableSet_Ioc]
    congr 1
    congr 1
    ext y
    exact ⟨fun h => ⟨⟨h.2.1,h.1⟩,h.2⟩,fun h => ⟨h.1.2,h.2⟩⟩
  · have hle : x ≤ -L := le_of_not_ge hx
    have hz : (waveIntervalMeasure L).restrict (Ioc x (-L)) = 0 := by
      unfold waveIntervalMeasure
      rw [Measure.restrict_restrict measurableSet_Ioc]
      have he : Ioc x (-L) ∩ Ioo (-L) L = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy =>
        (not_lt_of_ge hy.1.2) hy.2.1
      rw [he,Measure.restrict_empty]
    rw [g.value_eq_zero_left hle,intervalIntegral.integral_of_ge hle,hz,integral_zero_measure,neg_zero]

theorem WaveDirichletSection.continuous_value {L : ℝ} (g : WaveDirichletSection L) :
    Continuous g.value := by
  have h : ∀ a b, IntervalIntegrable g.gradient (waveIntervalMeasure L) a b :=
    fun a b => g.gradient_integrable.intervalIntegrable
  rw [show g.value = (fun x => ∫ y in (-L)..x, g.gradient y ∂waveIntervalMeasure L)
    from funext g.value_eq_primitive]
  exact intervalIntegral.continuous_primitive h (-L)

theorem WaveDirichletSection.hasCompactSupport_value {L : ℝ} (g : WaveDirichletSection L) :
    HasCompactSupport g.value := by
  apply (isCompact_Icc (a := -L) (b := L)).of_isClosed_subset isClosed_closure
  apply closure_minimal _ isClosed_Icc
  intro x hx
  exact ⟨le_of_not_gt fun h => hx (g.value_eq_zero_left h.le),
    le_of_not_gt fun h => hx (g.value_eq_zero_right h.le)⟩

theorem WaveDirichletSection.value_memLp {L : ℝ} (g : WaveDirichletSection L) :
    MemLp g.value 2 volume :=
  g.continuous_value.memLp_of_hasCompactSupport g.hasCompactSupport_value

theorem WaveDirichletSection.zeroGradient_memLp {L : ℝ} (g : WaveDirichletSection L) :
    MemLp g.zeroGradient 2 volume :=
  (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr (Lp.memLp g.gradient)

/-- Integration by parts for the zero extension of the Dirichlet
primitive, proved by Fubini against a compact smooth test. -/
theorem WaveDirichletSection.weakDerivative {L : ℝ} (g : WaveDirichletSection L) :
    IsWeakSpatialDerivative g.value g.zeroGradient := by
  intro φ hφ hφcs
  let S : Set (ℝ × ℝ) := {q | q.1 ≤ q.2}
  let F (y x : ℝ) := S.indicator (fun q => g.gradient q.1*deriv φ q.2) (y,x)
  have hφ' : Integrable (deriv φ) :=
    (hφ.continuous_deriv (by simp)).integrable_of_hasCompactSupport hφcs.deriv
  have hS : MeasurableSet S := measurableSet_le measurable_fst measurable_snd
  have hF : Integrable (Function.uncurry F) ((waveIntervalMeasure L).prod volume) :=
    (g.gradient_integrable.mul_prod hφ').indicator hS
  have hx (x : ℝ) : (∫ y, F y x ∂waveIntervalMeasure L) = g.value x*deriv φ x := by
    have he : (fun y => F y x) = (Iic x).indicator (fun y => g.gradient y*deriv φ x) := by
      funext y
      by_cases hy : y ≤ x <;> simp [F,S,indicator_apply,hy]
    rw [he,integral_indicator measurableSet_Iic,integral_mul_const]
    rfl
  have hy (y : ℝ) : (∫ x, F y x) = -(g.gradient y*φ y) := by
    have he : (fun x => F y x) = (Ici y).indicator (fun x => g.gradient y*deriv φ x) := by
      funext x
      by_cases hx' : y ≤ x <;> simp [F,S,indicator_apply,hx']
    rw [he,integral_indicator measurableSet_Ici,integral_const_mul,integral_Ici_eq_integral_Ioi,
      hφcs.integral_Ioi_deriv_eq (hφ.of_le (by simp)) y,mul_neg]
  have hSwap := integral_integral_swap hF
  simp_rw [hx,hy] at hSwap
  rw [integral_neg] at hSwap
  have he : (fun y => g.zeroGradient y*φ y) =
      (Ioo (-L) L).indicator (fun y => g.gradient y*φ y) := by
    funext y
    by_cases hy' : y ∈ Ioo (-L) L <;> simp [WaveDirichletSection.zeroGradient,hy']
  rw [he,integral_indicator measurableSet_Ioo]
  exact hSwap.symm

/-- The value and its gradient retain their full squared L² norms when
extended by zero. -/
theorem WaveDirichletSection.sq_integral_eq_interval {L : ℝ} (g : WaveDirichletSection L)
    (W : ℝ → ℝ) :
    (∫ x, W x*(g.value x)^2) = ∫ x, W x*(g.value x)^2 ∂waveIntervalMeasure L := by
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  rcases not_and_or.mp (show ¬(-L < x ∧ x < L) from hx) with hl | hr
  · rw [g.value_eq_zero_left (le_of_not_gt hl),zero_pow (by norm_num),mul_zero]
  · rw [g.value_eq_zero_right (le_of_not_gt hr),zero_pow (by norm_num),mul_zero]

theorem WaveDirichletSection.zeroGradient_sq_integral_eq_interval {L : ℝ}
    (g : WaveDirichletSection L) :
    (∫ x, (g.zeroGradient x)^2) = ∫ x, (g.gradient x)^2 ∂waveIntervalMeasure L := by
  have he : (fun x => (g.zeroGradient x)^2) = (Ioo (-L) L).indicator (fun x => (g.gradient x)^2) := by
    funext x
    by_cases hx : x ∈ Ioo (-L) L <;> simp [WaveDirichletSection.zeroGradient,hx]
  rw [he,integral_indicator measurableSet_Ioo]
  rfl

/-- The unit L² sphere of the Dirichlet class. -/
def WaveDirichletTest (L : ℝ) :=
  {g : WaveDirichletSection L // (∫ x, (g.value x)^2 ∂waveIntervalMeasure L) = 1}

/-- Zero extension of an interval test gives a genuine test for the
existing whole-line Rayleigh supremum with its weak derivative. -/
noncomputable def WaveDirichletTest.toSpatialTest {L : ℝ} (g : WaveDirichletTest L) :
    SpatialTest :=
  ⟨g.val.value,g.val.zeroGradient,g.val.value_memLp,g.val.zeroGradient_memLp,g.val.weakDerivative,
    (by
      have h := g.val.sq_integral_eq_interval (fun _ => 1)
      simp only [one_mul] at h
      exact h.trans g.property)⟩

/-- A C¹ function whose compact support lies inside the interval is
represented by its classical derivative in the Dirichlet class. -/
theorem exists_waveDirichletSection_of_compact {L : ℝ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (hSupp : tsupport f ⊆ Ioo (-L) L) :
    ∃ g : WaveDirichletSection L, g.value = f ∧
      g.zeroGradient =ᵐ[volume] deriv f := by
  let μ := waveIntervalMeasure L
  have hd : Continuous (deriv f) := (contDiff_one_iff_deriv.mp hf).2
  have hp : MemLp (deriv f) 2 μ := (hd.memLp_of_hasCompactSupport hfc.deriv).restrict _
  let p := hp.toLp (deriv f)
  have hpe : p =ᵐ[μ] deriv f := hp.coeFn_toLp
  have hzero (x : ℝ) (hx : x ∉ Ioo (-L) L) : deriv f x = 0 := by
    by_contra! hn
    exact hx (hSupp (support_deriv_subset hn))
  have hf0 : f L = 0 := by
    by_contra! hn
    exact (lt_irrefl L) (hSupp (subset_tsupport _ hn)).2
  have hpInt (x : ℝ) : (∫ y in Iic x, p y ∂μ) = f x := by
    have he := integral_congr_ae (ae_restrict_of_ae (s := Iic x) hpe)
    rw [he]
    have hμ : μ.restrict (Iic x) =
        ((volume : Measure ℝ).restrict (Iic x)).restrict (Ioo (-L) L) := by
      unfold μ waveIntervalMeasure
      rw [Measure.restrict_restrict measurableSet_Iic,Measure.restrict_restrict measurableSet_Ioo,
        inter_comm]
    rw [hμ,setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
      hfc.integral_Iic_deriv_eq hf x]
  have hMean : (∫ y, p y ∂μ) = 0 := by
    have h := hpInt L
    rw [waveIntervalMeasure_restrict_right le_rfl,hf0] at h
    exact h
  let g : WaveDirichletSection L := ⟨p,hMean⟩
  refine ⟨g,funext hpInt,?_⟩
  refine (ae_of_ae_restrict_of_ae_restrict_compl (t := Ioo (-L) L) ?_ ?_)
  · filter_upwards [hpe,ae_restrict_mem (μ := volume) (s := Ioo (-L) L) measurableSet_Ioo]
      with x hx hm
    exact (indicator_of_mem hm _).trans hx
  · filter_upwards [ae_restrict_mem (μ := volume) (s := (Ioo (-L) L)ᶜ)
      measurableSet_Ioo.compl] with x hx
    exact (indicator_of_notMem hx _).trans (hzero x hx).symm

theorem waveDirichletTest_nonempty {L : ℝ} (hL : 0 < L) : Nonempty (WaveDirichletTest L) := by
  let b : ContDiffBump (0 : ℝ) := ⟨L/4,L/2,by positivity,by linarith⟩
  have hb : ContDiff ℝ ∞ (b : ℝ → ℝ) := b.contDiff
  have hB0 : b 0 = 1 := b.one_of_mem_closedBall (by simp [b]; positivity)
  have hbs : tsupport (b : ℝ → ℝ) ⊆ Ioo (-L) L := by
    rw [b.tsupport_eq]
    intro x hx
    have h : |x| ≤ L/2 := by
      simpa only [Metric.mem_closedBall,Real.dist_eq,sub_zero,b] using hx
    obtain ⟨hl,hr⟩ := abs_le.mp h
    exact ⟨by linarith,by linarith⟩
  let A := ∫ x : ℝ, (b x)^2
  have hAi : Integrable (fun x : ℝ => (b x)^2) :=
    (hb.continuous.memLp_of_hasCompactSupport (p := 2) b.hasCompactSupport).integrable_sq
  have hA : 0 < A := integral_pos_of_integrable_nonneg_nonzero (x := (0 : ℝ))
    (hb.continuous.pow 2) hAi (fun x => sq_nonneg _) (by simp [hB0])
  let c := (Real.sqrt A)⁻¹
  let f (x : ℝ) := c*b x
  have hf : ContDiff ℝ 1 f := contDiff_const.mul (hb.of_le (by simp))
  have hfcs : HasCompactSupport f := b.hasCompactSupport.mul_left
  have hfs : tsupport f ⊆ Ioo (-L) L := by
    apply (closure_mono ?_).trans hbs
    intro x hx hx'
    exact hx (show c*b x=0 by rw [hx',mul_zero])
  obtain ⟨g,he,_⟩ := exists_waveDirichletSection_of_compact hf hfcs hfs
  have hNorm : (∫ x, (f x)^2) = 1 := by
    simp_rw [f,mul_pow]
    rw [integral_const_mul]
    change c^2*A=1
    dsimp [c]
    rw [inv_pow,Real.sq_sqrt hA.le,inv_mul_cancel₀ hA.ne']
  have h := g.sq_integral_eq_interval (fun _ => 1)
  simp only [one_mul,he] at h
  refine ⟨⟨g,?_⟩⟩
  rw [he]
  exact h.symm.trans hNorm

/-- The Dirichlet Rayleigh functional contains the full derivative
energy, with both terms integrated on the open interval. -/
noncomputable def waveIntervalRayleighForm {L : ℝ} (W : ℝ → ℝ)
    (g : WaveDirichletSection L) : ℝ :=
  (∫ x, W x*(g.value x)^2 ∂waveIntervalMeasure L) -
    ∫ x, (g.gradient x)^2 ∂waveIntervalMeasure L

/-- A bounded measurable potential gives genuine integrable energy
terms for every Dirichlet section. -/
theorem waveIntervalRayleighForm_integrable {L B : ℝ} {W : ℝ → ℝ}
    (hW : Measurable W) (hB : ∀ x, |W x| ≤ B) (g : WaveDirichletSection L) :
    Integrable (fun x => W x*(g.value x)^2) (waveIntervalMeasure L) ∧
      Integrable (fun x => (g.gradient x)^2) (waveIntervalMeasure L) := by
  let μ := waveIntervalMeasure L
  have hv : Integrable (fun x => (g.value x)^2) μ := g.value_memLp.integrable_sq.restrict
  have hm : Measurable (fun x => W x*(g.value x)^2) :=
    hW.mul (g.continuous_value.measurable.pow_const 2)
  refine ⟨(hv.const_mul B).mono' hm.aestronglyMeasurable (Eventually.of_forall fun x => ?_),
    (Lp.memLp g.gradient).integrable_sq⟩
  simp only [norm_mul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (g.value x))]
  exact mul_le_mul_of_nonneg_right (hB x) (sq_nonneg _)

/-- The real Dirichlet spectral value at unit interval L² norm. -/
noncomputable def waveIntervalLambda (L : ℝ) (W : ℝ → ℝ) : ℝ :=
  sSup (Set.range (fun g : WaveDirichletTest L => waveIntervalRayleighForm W g.val))

/-- The spectral value used for the lower bound takes the potential
at the left endpoint of the block, before any upward modulus shift. -/
noncomputable def waveLowerBlockLambda (m : ℕ) (i : Fin m) (L : ℝ)
    (V : UnitTime → ℝ → ℝ) : ℝ :=
  waveIntervalLambda L (V (waveBlockStart m i))

theorem waveIntervalRayleigh_range_nonempty {L : ℝ} (hL : 0 < L) (W : ℝ → ℝ) :
    (Set.range fun g : WaveDirichletTest L => waveIntervalRayleighForm W g.val).Nonempty := by
  have : Nonempty (WaveDirichletTest L) := waveDirichletTest_nonempty hL
  exact Set.range_nonempty _

theorem WaveDirichletTest.form_eq_spatial {L : ℝ} (g : WaveDirichletTest L) (W : ℝ → ℝ) :
    waveIntervalRayleighForm W g.val =
      SWEExactMomentsR4.Variational.form volume
        g.toSpatialTest.value g.toSpatialTest.kinetic W := by
  unfold waveIntervalRayleighForm SWEExactMomentsR4.Variational.form SpatialTest.kinetic
  change _ = (∫ x, W x*(g.val.value x)^2) - ∫ x, (g.val.zeroGradient x)^2
  rw [g.val.sq_integral_eq_interval W,g.val.zeroGradient_sq_integral_eq_interval]

theorem waveIntervalRayleigh_range_bddAbove {L B : ℝ} {W : ℝ → ℝ} (hm : Measurable W)
    (hW : ∀ x, |W x| ≤ B) :
    BddAbove (Set.range fun g : WaveDirichletTest L => waveIntervalRayleighForm W g.val) := by
  obtain ⟨b,hb⟩ := spatialRayleigh_bddAbove W B hm hW
  refine ⟨b,?_⟩
  rintro _ ⟨g,rfl⟩
  change waveIntervalRayleighForm W g.val ≤ _
  rw [WaveDirichletTest.form_eq_spatial g W]
  exact hb ⟨g.toSpatialTest,rfl⟩

/-- The interval Rayleigh values are bounded above by the whole-line
spectral value, via the exact zero-extension identity. -/
theorem waveIntervalLambda_le_spatialLambda {L B : ℝ} (hL : 0 < L)
    {W : ℝ → ℝ} (hm : Measurable W) (hW : ∀ x, |W x| ≤ B) :
    waveIntervalLambda L W ≤ spatialLambda W := by
  apply csSup_le (waveIntervalRayleigh_range_nonempty hL W)
  rintro _ ⟨g,rfl⟩
  change waveIntervalRayleighForm W g.val ≤ _
  rw [WaveDirichletTest.form_eq_spatial g W]
  exact le_csSup (spatialRayleigh_bddAbove W B hm hW) ⟨g.toSpatialTest,rfl⟩

theorem waveIntervalLambda_le_bound {L B : ℝ} (hL : 0 < L)
    {W : ℝ → ℝ} (hm : Measurable W) (hW : ∀ x, |W x| ≤ B) :
    waveIntervalLambda L W ≤ B :=
  (waveIntervalLambda_le_spatialLambda hL hm hW).trans (spatialLambda_le W B hm hW)

/-- The squared Hilbert norm of the derivative is the kinetic term. -/
theorem waveIntervalGradient_norm_sq {L : ℝ} (p : Lp ℝ 2 (waveIntervalMeasure L)) :
    ‖p‖^2 = ∫ x, (p x)^2 ∂waveIntervalMeasure L := by
  rw [← real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
  simp [pow_two]

/-- A Dirichlet primitive has the uniform one-half Hölder estimate
used to extract a maximizing subsequence. -/
theorem WaveDirichletSection.value_holder {L : ℝ} (g : WaveDirichletSection L) {a b : ℝ}
    (hab : a ≤ b) :
    |g.value b-g.value a| ≤ ‖g.gradient‖*Real.sqrt (b-a) := by
  let μ := waveIntervalMeasure L
  let p := g.gradient
  let ν := μ.restrict (Ioc a b)
  have hν : IsFiniteMeasure ν := inferInstance
  have hp : MemLp p 2 ν := (Lp.memLp p).restrict _
  have hone : MemLp (fun _ : ℝ => (1 : ℝ)) 2 ν := memLp_const _
  have hcc : Real.HolderConjugate (2 : ℝ) 2 := Real.holderConjugate_iff.mpr (by norm_num)
  have hc := integral_mul_norm_le_Lp_mul_Lq (μ := ν) hcc
    (by simpa using hp) (by simpa using hone)
  simp only [Real.norm_eq_abs,abs_one,mul_one,Real.rpow_two,sq_abs,
    ← Real.sqrt_eq_rpow,integral_const,smul_eq_mul] at hc
  have hp2 : Integrable (fun x => (p x)^2) μ := (Lp.memLp p).integrable_sq
  have hq : (∫ x, (p x)^2 ∂ν) ≤ ‖p‖^2 := by
    rw [waveIntervalGradient_norm_sq]
    exact setIntegral_le_integral hp2 (Eventually.of_forall fun x => sq_nonneg _)
  have hmass : ν.real univ ≤ b-a := by
    change ((μ.restrict (Ioc a b)) univ).toReal ≤ b-a
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
    have hle : μ (Ioc a b) ≤ (volume : Measure ℝ) (Ioc a b) :=
      Measure.restrict_apply_le _ _
    refine (ENNReal.toReal_mono measure_Ioc_lt_top.ne hle).trans_eq ?_
    rw [Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  have hpr :
      g.value b-g.value a = ∫ x, p x ∂ν := by
    rw [g.value_eq_primitive b,g.value_eq_primitive a,
      intervalIntegral.integral_interval_sub_left g.gradient_integrable.intervalIntegrable
        g.gradient_integrable.intervalIntegrable,intervalIntegral.integral_of_le hab]
  rw [hpr,← Real.norm_eq_abs]
  calc
    ‖∫ x, p x ∂ν‖ ≤ ∫ x, ‖p x‖ ∂ν := norm_integral_le_integral_norm _
    _ ≤ Real.sqrt (∫ x, (p x)^2 ∂ν)*Real.sqrt (ν.real univ) := by
      simpa only [Real.norm_eq_abs,mul_one,one_pow] using hc
    _ ≤ ‖p‖*Real.sqrt (b-a) := by
      apply mul_le_mul
      · rw [← Real.sqrt_sq (norm_nonneg p)]
        exact Real.sqrt_le_sqrt hq
      · exact Real.sqrt_le_sqrt hmass
      · exact Real.sqrt_nonneg _
      · exact norm_nonneg _

/-- Scalar multiplication in the primitive representation of the
Dirichlet space. -/
noncomputable def WaveDirichletSection.smul {L : ℝ} (c : ℝ) (g : WaveDirichletSection L) :
    WaveDirichletSection L where
  gradient := c • g.gradient
  integral_zero := by
    rw [integral_congr_ae (Lp.coeFn_smul c g.gradient)]
    simp only [Pi.smul_apply,smul_eq_mul,integral_const_mul,g.integral_zero,mul_zero]

theorem WaveDirichletSection.value_smul {L : ℝ} (c : ℝ) (g : WaveDirichletSection L) (x : ℝ) :
    (g.smul c).value x = c*g.value x := by
  unfold WaveDirichletSection.value WaveDirichletSection.smul
  rw [integral_congr_ae (ae_restrict_of_ae (s := Iic x) (Lp.coeFn_smul c g.gradient))]
  simp only [Pi.smul_apply,smul_eq_mul,integral_const_mul]

private theorem WaveDirichletSection.sq_integral_pos {L : ℝ} (g : WaveDirichletSection L)
    {x : ℝ} (hx : g.value x ≠ 0) :
    0 < ∫ y, (g.value y)^2 ∂waveIntervalMeasure L := by
  have he := g.sq_integral_eq_interval (fun _ => 1)
  simp only [one_mul] at he
  rw [← he]
  exact integral_pos_of_integrable_nonneg_nonzero (x := x)
    (g.continuous_value.pow 2) g.value_memLp.integrable_sq
    (fun y => sq_nonneg _) (pow_ne_zero _ hx)

/-- The interval Rayleigh inequality before normalization, including
the zero section. It holds with the same possibly negative spectral value. -/
theorem waveIntervalRayleighForm_le_lambda_mul_sq {L B : ℝ} {W : ℝ → ℝ}
    (hm : Measurable W) (hW : ∀ x, |W x| ≤ B) (g : WaveDirichletSection L) :
    waveIntervalRayleighForm W g ≤ waveIntervalLambda L W *
      (∫ x, (g.value x)^2 ∂waveIntervalMeasure L) := by
  by_cases hzero : g.value = (fun _ => 0)
  · unfold waveIntervalRayleighForm
    simp only [hzero,zero_pow (by norm_num : 2 ≠ 0),mul_zero,integral_zero,zero_sub,neg_nonpos]
    exact integral_nonneg fun _ => sq_nonneg _
  obtain ⟨x,hx⟩ : ∃ x, g.value x ≠ 0 := by
    by_contra! hz
    exact hzero (funext hz)
  let A := ∫ y, (g.value y)^2 ∂waveIntervalMeasure L
  have hA : 0 < A := g.sq_integral_pos hx
  let c := (Real.sqrt A)⁻¹
  have hc : c^2*A = 1 := by
    dsimp [c]
    rw [inv_pow,Real.sq_sqrt hA.le,inv_mul_cancel₀ hA.ne']
  have hm0 : (∫ y, ((g.smul c).value y)^2 ∂waveIntervalMeasure L) = c^2*A := by
    simp_rw [g.value_smul,mul_pow]
    rw [integral_const_mul]
  let G : WaveDirichletTest L := ⟨g.smul c,hm0.trans hc⟩
  have hle : waveIntervalRayleighForm W (g.smul c) ≤ waveIntervalLambda L W :=
    le_csSup (waveIntervalRayleigh_range_bddAbove hm hW) ⟨G,rfl⟩
  have hpot : (fun y => W y*((g.smul c).value y)^2) =
      fun y => c^2*(W y*(g.value y)^2) := by
    funext y
    rw [g.value_smul]
    ring
  have hkin : (∫ y, ((g.smul c).gradient y)^2 ∂waveIntervalMeasure L) =
      c^2*(∫ y, (g.gradient y)^2 ∂waveIntervalMeasure L) := by
    have he : ∀ᵐ y ∂waveIntervalMeasure L, ((g.smul c).gradient y)^2 =
        c^2*(g.gradient y)^2 :=
      (Lp.coeFn_smul c g.gradient).mono fun y hy => by
        change ((c • g.gradient) y)^2 = _
        rw [hy,Pi.smul_apply,smul_eq_mul,mul_pow]
    rw [integral_congr_ae he,integral_const_mul]
  unfold waveIntervalRayleighForm at hle
  rw [hpot,integral_const_mul,hkin,← mul_sub] at hle
  have hc0 : 0 < c^2 := sq_pos_of_pos (inv_pos.mpr (Real.sqrt_pos.2 hA))
  apply (mul_le_mul_iff_of_pos_left hc0).mp
  calc
    _ ≤ waveIntervalLambda L W := hle
    _ = c^2*(waveIntervalLambda L W*A) := by rw [mul_left_comm,hc,mul_one]

end SWEColored
