module

public import SWEExactMomentsR6.DeterministicWaveIntervalEulerLagrange
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic

/-!
Unqualified numbered references are to the deterministic wave note, arXiv:2611.38873v1.
-/

@[expose] public section
set_option autoImplicit false

open MeasureTheory Set Filter SWER6Amplitude
open scoped Topology ENNReal NNReal

namespace SWEColored

private noncomputable def smoothAbsProfile (e : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.sqrt ((u x)^2+e^2)-e

private noncomputable def smoothAbsSlope (e : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  u x*deriv u x / Real.sqrt ((u x)^2+e^2)

private noncomputable def absSlope (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  u x*deriv u x / |u x|

private theorem absSlope_le (u : ℝ → ℝ) (x : ℝ) : |absSlope u x| ≤ |deriv u x| := by
  by_cases h : u x = 0
  · simp [absSlope,h]
  · unfold absSlope
    rw [abs_div,abs_mul,abs_abs,mul_div_cancel_left₀ _ (abs_ne_zero.mpr h)]

private theorem smoothAbsSlope_le (u : ℝ → ℝ) (x : ℝ) {e : ℝ} (he : 0 < e) :
    |smoothAbsSlope e u x| ≤ |deriv u x| := by
  have hp : 0 < Real.sqrt ((u x)^2+e^2) := Real.sqrt_pos.2 (by positivity)
  have hu : |u x| ≤ Real.sqrt ((u x)^2+e^2) := by
    rw [← Real.sqrt_sq_eq_abs (u x)]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg e))
  unfold smoothAbsSlope
  rw [abs_div,abs_mul,abs_of_nonneg hp.le]
  exact (div_le_iff₀ hp).2 (by
    rw [mul_comm |deriv u x|]
    exact mul_le_mul_of_nonneg_right hu (abs_nonneg _))

private theorem hasDerivAt_smoothAbsProfile {u : ℝ → ℝ} (hu : Differentiable ℝ u)
    {e : ℝ} (he : 0 < e) (x : ℝ) :
    HasDerivAt (smoothAbsProfile e u) (smoothAbsSlope e u x) x := by
  have hg : HasDerivAt (fun y => (u y)^2+e^2) (2*u x*deriv u x) x := by
    have h := ((hu x).hasDerivAt.pow 2).add_const (e^2)
    simpa only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSubDiff,pow_one] using h
  have hp : 0 < (u x)^2+e^2 := by positivity
  have h := (hg.sqrt hp.ne').sub_const e
  unfold smoothAbsProfile smoothAbsSlope
  convert h using 1
  have hpos : 0 < Real.sqrt ((u x)^2+e^2) := Real.sqrt_pos.2 hp
  field_simp

private noncomputable def smoothAbsMesh (n : ℕ) : ℝ :=
  ((n : ℝ)+1)⁻¹

private theorem smoothAbsMesh_pos (n : ℕ) : 0 < smoothAbsMesh n := by
  unfold smoothAbsMesh
  positivity

private theorem smoothAbsMesh_tendsto : Tendsto smoothAbsMesh atTop (𝓝 0) := by
  have hh : Tendsto (fun n : ℕ => (n : ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  exact tendsto_inv_atTop_zero.comp hh

private theorem absSlope_measurable {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u) : Measurable (absSlope u) :=
  (hu.continuous.measurable.mul (contDiff_one_iff_deriv.mp hu).2.measurable).div
    (continuous_abs.comp hu.continuous).measurable

private theorem integral_absSlope_eq_abs {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u)
    {a x : ℝ} (ha : u a = 0) (hax : a ≤ x) :
    (∫ y in a..x, absSlope u y) = |u x| := by
  let e := smoothAbsMesh
  let ν := (volume : Measure ℝ).restrict (Ioc a x)
  have hc := (contDiff_one_iff_deriv.mp hu).2
  have hd := hu.differentiable (by simp)
  have hInt : Integrable (fun y => |deriv u y|) ν :=
    (hc.abs.continuousOn.integrableOn_compact (μ := volume) (isCompact_Icc (a := a) (b := x))).mono_set
      Ioc_subset_Icc_self
  have hcSlope (n : ℕ) : Continuous (smoothAbsSlope (e n) u) := by
    have hden : Continuous (fun y => Real.sqrt ((u y)^2+(e n)^2)) :=
      Real.continuous_sqrt.comp ((hu.continuous.pow 2).add continuous_const)
    exact (hu.continuous.mul hc).div hden (fun y =>
      (Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (smoothAbsMesh_pos n)))).ne')
  have hlimit (y : ℝ) : Tendsto (fun n => smoothAbsSlope (e n) u y) atTop (𝓝 (absSlope u y)) := by
    by_cases h : u y=0
    · simp [smoothAbsSlope,absSlope,h]
    · have hden : Tendsto (fun n => Real.sqrt ((u y)^2+(e n)^2)) atTop (𝓝 |u y|) := by
        have h' := (tendsto_const_nhds (x := (u y)^2)).add (smoothAbsMesh_tendsto.pow 2)
        simpa only [Function.comp_def,e,zero_pow (by norm_num : 2 ≠ 0),add_zero,Real.sqrt_sq_eq_abs] using
          Real.continuous_sqrt.continuousAt.tendsto.comp h'
      exact (tendsto_const_nhds (x := u y*deriv u y)).div hden (abs_ne_zero.mpr h)
  have hConv := tendsto_integral_of_dominated_convergence (μ := ν)
    (fun y => |deriv u y|) (fun n => (hcSlope n).aestronglyMeasurable) hInt
    (fun n => Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs]
      exact smoothAbsSlope_le u y (smoothAbsMesh_pos n))
    (Eventually.of_forall hlimit)
  have hFTC (n : ℕ) : (∫ y, smoothAbsSlope (e n) u y ∂ν) = smoothAbsProfile (e n) u x := by
    change (∫ y in Ioc a x, smoothAbsSlope (e n) u y) = _
    rw [← intervalIntegral.integral_of_le hax,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun y _ => hasDerivAt_smoothAbsProfile hd (smoothAbsMesh_pos n) y)
        ((hcSlope n).intervalIntegrable a x)]
    have ha0 : smoothAbsProfile (e n) u a = 0 := by
      simp [smoothAbsProfile,ha,Real.sqrt_sq (show 0 ≤ e n from (smoothAbsMesh_pos n).le)]
    rw [ha0,sub_zero]
  have hVal : Tendsto (fun n => smoothAbsProfile (e n) u x) atTop (𝓝 |u x|) := by
    have h' := (tendsto_const_nhds (x := (u x)^2)).add (smoothAbsMesh_tendsto.pow 2)
    have h'' := Real.continuous_sqrt.continuousAt.tendsto.comp h'
    simpa only [smoothAbsProfile,Function.comp_def,e,zero_pow (by norm_num : 2 ≠ 0),add_zero,Real.sqrt_sq_eq_abs,sub_zero]
      using h''.sub smoothAbsMesh_tendsto
  have hEq : (fun n => ∫ y, smoothAbsSlope (e n) u y ∂ν) =
      fun n => smoothAbsProfile (e n) u x := funext hFTC
  rw [hEq] at hConv
  rw [intervalIntegral.integral_of_le hax]
  exact tendsto_nhds_unique hConv hVal

private theorem continuous_memLp_on_waveInterval {L : ℝ} {f : ℝ → ℝ} (hf : Continuous f) :
    MemLp f 2 (waveIntervalMeasure L) :=
  (memLp_two_iff_integrable_sq hf.measurable.aestronglyMeasurable).mpr
    (((hf.pow 2).continuousOn.integrableOn_compact (μ := volume)
      (isCompact_Icc (a := -L) (b := L))).mono_set Ioo_subset_Icc_self)

/-- Taking the absolute value of the values of a regular Dirichlet
section gives a section of the same mass and no greater kinetic energy. -/
theorem waveDirichletSection_exists_abs {L : ℝ} (hL : 0 < L) (g : WaveDirichletSection L)
    {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u) (hEq : EqOn u g.value (Icc (-L) L))
    (hGradient : g.gradient =ᵐ[waveIntervalMeasure L] deriv u) :
    ∃ k : WaveDirichletSection L, (∀ x, k.value x = |g.value x|) ∧
      (∫ x, (k.gradient x)^2 ∂waveIntervalMeasure L) ≤
        (∫ x, (g.gradient x)^2 ∂waveIntervalMeasure L) := by
  let μ := waveIntervalMeasure L
  let f := absSlope u
  have hfl : MemLp f 2 μ := (continuous_memLp_on_waveInterval (contDiff_one_iff_deriv.mp hu).2).mono
    (absSlope_measurable hu).aestronglyMeasurable
    (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using absSlope_le u x)
  let p := hfl.toLp f
  have hpe : p =ᵐ[μ] f := hfl.coeFn_toLp
  have hlr : -L ≤ L := by linarith
  have hl : u (-L)=0 := (hEq ⟨le_rfl,hlr⟩).trans (g.value_eq_zero_left le_rfl)
  have hr : u L=0 := (hEq ⟨hlr,le_rfl⟩).trans (g.value_eq_zero_right le_rfl)
  have hEnd (x : ℝ) (hx : x ∈ Icc (-L) L) :
      (∫ y in (-L)..x, p y ∂μ) = |u x| := by
    rw [intervalIntegral.integral_congr_ae (hpe.mono fun _ h _ => h),
      waveIntervalMeasure_intervalIntegral hx]
    exact integral_absSlope_eq_abs hu hl hx.1
  have hMean : (∫ y, p y ∂μ)=0 := by
    have hh := hEnd L ⟨hlr,le_rfl⟩
    rw [hr,abs_zero,intervalIntegral.integral_of_le hlr] at hh
    have he : μ.restrict (Ioc (-L) L)=μ := by
      unfold μ waveIntervalMeasure
      rw [Measure.restrict_restrict measurableSet_Ioc,inter_eq_right.mpr Ioo_subset_Ioc_self]
    rw [he] at hh
    exact hh
  let k : WaveDirichletSection L := ⟨p,hMean⟩
  refine ⟨k,?_,?_⟩
  · intro x
    by_cases hx : x ∈ Icc (-L) L
    · rw [k.value_eq_primitive,← hEq hx]
      exact hEnd x hx
    · rcases not_and_or.mp (show ¬(-L ≤ x ∧ x ≤ L) from hx) with hl' | hr'
      · rw [k.value_eq_zero_left (le_of_not_ge hl'),g.value_eq_zero_left (le_of_not_ge hl'),abs_zero]
      · rw [k.value_eq_zero_right (le_of_not_ge hr'),g.value_eq_zero_right (le_of_not_ge hr'),abs_zero]
  · apply integral_mono_ae (Lp.memLp k.gradient).integrable_sq (Lp.memLp g.gradient).integrable_sq
    filter_upwards [hpe,hGradient] with x hp' hg
    change (p x)^2 ≤ (g.gradient x)^2
    rw [hp',hg]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (absSlope_le u x) 2

/-- The interval Rayleigh supremum has a nonnegative normalized
maximizer, obtained as the absolute value of a regular maximizer. -/
theorem waveIntervalLambda_attained_nonneg {L B : ℝ} (hL : 0 < L)
    {W : ℝ → ℝ} (hWc : Continuous W) (hW : ∀ x, |W x| ≤ B) :
    ∃ g : WaveDirichletSection L,
      (∫ x, (g.value x)^2 ∂waveIntervalMeasure L) = 1 ∧
      waveIntervalRayleighForm W g = waveIntervalLambda L W ∧ ∀ x, 0 ≤ g.value x := by
  obtain ⟨g,hg,hMax⟩ := waveIntervalLambda_attained hL hWc.measurable hW
  obtain ⟨u,hu,hEq,hG,_⟩ :=
    waveIntervalMaximizer_exists_contDiff_extension hL hWc hW g hg hMax
  obtain ⟨k,hk,hK⟩ := waveDirichletSection_exists_abs hL g (hu.of_le (by norm_num)) hEq hG
  have hn : (∫ x, (k.value x)^2 ∂waveIntervalMeasure L) = 1 := by
    simpa only [hk,sq_abs] using hg
  refine ⟨k,hn,le_antisymm ?_ ?_,fun x => hk x ▸ abs_nonneg _⟩
  · have h := waveIntervalRayleighForm_le_lambda_mul_sq hWc.measurable hW k
    simpa only [hn,mul_one] using h
  · rw [← hMax]
    unfold waveIntervalRayleighForm
    simp only [hk,sq_abs]
    exact sub_le_sub_left hK _

private theorem interval_eigenfunction_eq_zero_of_zero_data {L B a : ℝ} {W u : ℝ → ℝ}
    (hW : ∀ x, |W x| ≤ B) (hu : ContDiff ℝ 2 u)
    (hODE : ∀ x ∈ Icc (-L) L, HasDerivAt (deriv u) ((a-W x)*u x) x)
    {z : ℝ} (hz : z ∈ Icc (-L) L) (h0 : u z=0) (h1 : deriv u z=0) :
    ∀ x ∈ Icc (-L) L, u x=0 := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hW 0)
  let K : ℝ≥0 := ⟨1+(|a|+B),by positivity⟩
  let v (t : ℝ) (p : ℝ × ℝ) := (p.2,(a-W t)*p.1)
  have hv (t : ℝ) : LipschitzWith K (v t) := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    rw [dist_eq_norm,dist_eq_norm]
    have he : v t p-v t q = ((p-q).2,(a-W t)*(p-q).1) := by
      apply Prod.ext
      · rfl
      · dsimp [v]
        ring
    rw [he,Prod.norm_def]
    apply max_le
    · have hK : (1 : ℝ) ≤ K := by
        change (1 : ℝ) ≤ 1+(|a|+B)
        linarith [abs_nonneg a]
      exact (norm_snd_le (p-q)).trans (le_mul_of_one_le_left (norm_nonneg _) hK)
    · rw [norm_mul,Real.norm_eq_abs]
      have hCoef : |a-W t| ≤ |a|+B := (abs_sub _ _).trans (add_le_add le_rfl (hW t))
      have hh : |a|+B ≤ (K : ℝ) := by
        change |a|+B ≤ 1+(|a|+B)
        linarith
      exact mul_le_mul (hCoef.trans hh) (norm_fst_le (p-q)) (norm_nonneg _) K.coe_nonneg
  let f (t : ℝ) := (u t,deriv u t)
  have hfc : Continuous f := hu.continuous.prodMk (hu.continuous_deriv (by norm_num))
  have hf (t : ℝ) (ht : t ∈ Icc (-L) L) : HasDerivAt f (v t (f t)) t :=
    ((hu.differentiable (by norm_num) t).hasDerivAt).prodMk (hODE t ht)
  have hZ (t : ℝ) : HasDerivAt (fun _ : ℝ => (0 : ℝ × ℝ)) (v t 0) t := by
    have he : v t 0=0 := by simp [v]
    rw [he]
    exact hasDerivAt_const _ _
  have hz' : f z=0 := by simp [f,h0,h1]
  intro x hx
  rcases le_total z x with hzx | hxz
  · have hh := ODE_solution_unique_of_mem_Icc_right
      (v := v) (s := fun _ => univ) (K := K) (a := z) (b := x) (f := f) (g := fun _ => 0)
      (fun t _ => (hv t).lipschitzOnWith) hfc.continuousOn
      (fun t ht => (hf t ⟨hz.1.trans ht.1,ht.2.le.trans hx.2⟩).hasDerivWithinAt)
      (fun _ _ => mem_univ _) continuousOn_const (fun t _ => (hZ t).hasDerivWithinAt)
      (fun _ _ => mem_univ _) hz' (show x ∈ Icc z x from ⟨hzx,le_rfl⟩)
    exact congrArg Prod.fst hh
  · have hh := ODE_solution_unique_of_mem_Icc_left
      (v := v) (s := fun _ => univ) (K := K) (a := x) (b := z) (f := f) (g := fun _ => 0)
      (fun t _ => (hv t).lipschitzOnWith) hfc.continuousOn
      (fun t ht => (hf t ⟨hx.1.trans ht.1.le,ht.2.trans hz.2⟩).hasDerivWithinAt)
      (fun _ _ => mem_univ _) continuousOn_const (fun t _ => (hZ t).hasDerivWithinAt)
      (fun _ _ => mem_univ _) hz' (show x ∈ Icc x z from ⟨le_rfl,hxz⟩)
    exact congrArg Prod.fst hh

private theorem deriv_nonneg_at_left_of_interval_nonneg {a b : ℝ} (hab : a < b)
    {u : ℝ → ℝ} (hf : DifferentiableAt ℝ u a) (ha : u a=0)
    (hu : ∀ x ∈ Icc a b, 0 ≤ u x) : 0 ≤ deriv u a := by
  apply ge_of_tendsto hf.hasDerivAt.tendsto_slope_zero_right
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hab)] with t ht
  rw [smul_eq_mul,ha,sub_zero]
  exact mul_nonneg (inv_nonneg.mpr ht.1.le)
    (hu (a+t) ⟨by linarith [ht.1],by linarith [ht.2]⟩)

private theorem deriv_nonpos_at_right_of_interval_nonneg {a b : ℝ} (hab : a < b)
    {u : ℝ → ℝ} (hf : DifferentiableAt ℝ u b) (hb : u b=0)
    (hu : ∀ x ∈ Icc a b, 0 ≤ u x) : deriv u b ≤ 0 := by
  apply le_of_tendsto hf.hasDerivAt.tendsto_slope_zero_left
  filter_upwards [Ioo_mem_nhdsLT (sub_neg.mpr hab)] with t ht
  rw [smul_eq_mul,hb,sub_zero]
  exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr ht.2.le)
    (hu (b+t) ⟨by linarith [ht.1],by linarith [ht.2]⟩)

/-- A positive interval eigenfunction and its Dirichlet section.
The ordinary derivatives are taken on its explicit C² extension,
so at the endpoints they equal the one-sided interval derivatives. -/
structure WaveDirichletEigenfunction (L : ℝ) (W : ℝ → ℝ) where
  dirichlet : WaveDirichletSection L
  value : ℝ → ℝ
  contDiff_value : ContDiff ℝ 2 value
  value_agrees : EqOn value dirichlet.value (Icc (-L) L)
  gradient_agrees : dirichlet.gradient =ᵐ[waveIntervalMeasure L] deriv value
  equation : ∀ x ∈ Icc (-L) L,
    HasDerivAt (deriv value) ((waveIntervalLambda L W-W x)*value x) x
  left_zero : value (-L) = 0
  right_zero : value L = 0
  positive : ∀ x ∈ Ioo (-L) L, 0 < value x
  left_deriv_pos : 0 < deriv value (-L)
  right_deriv_neg : deriv value L < 0

/-- The positive Dirichlet maximizer of Lemma 4.2, at unit interval L²
norm, with the classical equation and strict endpoint derivative signs. -/
theorem waveIntervalLambda_positiveEigenfunction {L B : ℝ} (hL : 0 < L)
    {W : ℝ → ℝ} (hWc : Continuous W) (hW : ∀ x, |W x| ≤ B) :
    ∃ ψ : WaveDirichletEigenfunction L W,
      (∫ x, (ψ.value x)^2 ∂waveIntervalMeasure L)=1 ∧
      waveIntervalRayleighForm W ψ.dirichlet = waveIntervalLambda L W := by
  obtain ⟨g,hn,hM,hg⟩ := waveIntervalLambda_attained_nonneg hL hWc hW
  obtain ⟨u,hu,hEq,hDeriv,ho⟩ :=
    waveIntervalMaximizer_exists_contDiff_extension hL hWc hW g hn hM
  have hnneg (x : ℝ) (hx : x ∈ Icc (-L) L) : 0 ≤ u x := (hEq hx).symm ▸ hg x
  have hLR : -L < L := by linarith
  have hl : u (-L)=0 := (hEq ⟨le_rfl,hLR.le⟩).trans (g.value_eq_zero_left le_rfl)
  have hr : u L=0 := (hEq ⟨hLR.le,le_rfl⟩).trans (g.value_eq_zero_right le_rfl)
  have hNoDoubleZero (t : ℝ) (ht : t ∈ Icc (-L) L) (ht0 : u t=0) :
      deriv u t ≠ 0 := by
    intro ht1
    have hz := interval_eigenfunction_eq_zero_of_zero_data hW hu ho ht ht0 ht1
    have he : (∫ x, (g.value x)^2 ∂waveIntervalMeasure L)=0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo (-L) L) measurableSet_Ioo] with x hx
      have hh := Ioo_subset_Icc_self hx
      rw [← hEq hh,hz x hh]
      simp
    rw [he] at hn
    norm_num at hn
  have hp (t : ℝ) (ht : t ∈ Ioo (-L) L) : 0 < u t := by
    have ht' := Ioo_subset_Icc_self ht
    refine lt_of_le_of_ne (hnneg t ht') ?_
    intro hz
    have hmin : IsLocalMin u t := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
      rw [← hz]
      exact hnneg x (Ioo_subset_Icc_self hx)
    exact hNoDoubleZero t ht' hz.symm hmin.deriv_eq_zero
  have hDiff := hu.differentiable (by norm_num)
  have hleft : 0 < deriv u (-L) :=
    lt_of_le_of_ne (deriv_nonneg_at_left_of_interval_nonneg hLR (hDiff _) hl hnneg)
      (hNoDoubleZero _ ⟨le_rfl,hLR.le⟩ hl).symm
  have hright : deriv u L < 0 :=
    lt_of_le_of_ne (deriv_nonpos_at_right_of_interval_nonneg hLR (hDiff _) hr hnneg)
      (hNoDoubleZero _ ⟨hLR.le,le_rfl⟩ hr)
  refine ⟨⟨g,u,hu,hEq,hDeriv,ho,hl,hr,hp,hleft,hright⟩,?_,hM⟩
  change (∫ x, (u x)^2 ∂waveIntervalMeasure L)=1
  rw [← hn]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo (-L) L) measurableSet_Ioo] with x hx
  exact congrArg (fun y : ℝ => y^2) (hEq (Ioo_subset_Icc_self hx))

/-- The classical equation of Lemma 4.2 on the open interval. -/
theorem WaveDirichletEigenfunction.classical_equation {L : ℝ} {W : ℝ → ℝ}
    (ψ : WaveDirichletEigenfunction L W) {x : ℝ} (hx : x ∈ Ioo (-L) L) :
    deriv (deriv ψ.value) x+W x*ψ.value x = waveIntervalLambda L W*ψ.value x := by
  rw [(ψ.equation x (Ioo_subset_Icc_self hx)).deriv]
  ring

/-- The extension's slope gives the derivative within the closed
interval of the actual Dirichlet values. -/
theorem WaveDirichletEigenfunction.hasDerivWithinAt_dirichlet {L : ℝ} {W : ℝ → ℝ}
    (ψ : WaveDirichletEigenfunction L W) {x : ℝ} (hx : x ∈ Icc (-L) L) :
    HasDerivWithinAt ψ.dirichlet.value (deriv ψ.value x) (Icc (-L) L) x :=
  ((ψ.contDiff_value.differentiable (by norm_num) x).hasDerivAt.hasDerivWithinAt).congr
    (fun y hy => (ψ.value_agrees hy).symm) (ψ.value_agrees hx).symm

private noncomputable def WaveDirichletEigenfunction.scale {L : ℝ} {W : ℝ → ℝ}
    (ψ : WaveDirichletEigenfunction L W) {c : ℝ} (hc : 0 < c) :
    WaveDirichletEigenfunction L W := by
  let f (x : ℝ) := c*ψ.value x
  have hf : ContDiff ℝ 2 f := contDiff_const.mul ψ.contDiff_value
  have hd : deriv f = fun x => c*deriv ψ.value x :=
    funext fun x => (((ψ.contDiff_value.differentiable (by norm_num)) x).hasDerivAt.const_mul c).deriv
  refine ⟨ψ.dirichlet.smul c,f,hf,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    rw [WaveDirichletSection.value_smul]
    exact congrArg (fun y : ℝ => c*y) (ψ.value_agrees hx)
  · rw [hd]
    filter_upwards [Lp.coeFn_smul c ψ.dirichlet.gradient,ψ.gradient_agrees] with x h1 h2
    change ((c • ψ.dirichlet.gradient) x) = c*deriv ψ.value x
    rw [h1,Pi.smul_apply,h2,smul_eq_mul]
  · intro x hx
    rw [hd]
    have h := (ψ.equation x hx).const_mul c
    convert h using 1
    dsimp [f]
    ring
  · simp [f,ψ.left_zero]
  · simp [f,ψ.right_zero]
  · exact fun x hx => mul_pos hc (ψ.positive x hx)
  · rw [hd]
    exact mul_pos hc ψ.left_deriv_pos
  · rw [hd]
    exact mul_neg_of_pos_of_neg hc ψ.right_deriv_neg

private theorem WaveDirichletEigenfunction.integral_pos {L : ℝ} (hL : 0 < L)
    {W : ℝ → ℝ} (ψ : WaveDirichletEigenfunction L W) :
    0 < ∫ x, ψ.value x ∂waveIntervalMeasure L := by
  have hi : Integrable ψ.value (waveIntervalMeasure L) :=
    (continuous_memLp_on_waveInterval ψ.contDiff_value.continuous).integrable (by norm_num)
  have hn : 0 ≤ᵐ[waveIntervalMeasure L] ψ.value := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo (-L) L) measurableSet_Ioo] with x hx
    exact (ψ.positive x hx).le
  apply (integral_pos_iff_support_of_nonneg_ae hn hi).2
  have hs : Ioo (-L) L ⊆ Function.support ψ.value := fun x hx => (ψ.positive x hx).ne'
  refine lt_of_lt_of_le ?_ (measure_mono hs)
  rw [waveIntervalMeasure,Measure.restrict_apply measurableSet_Ioo,inter_self,Real.volume_Ioo,
    ENNReal.ofReal_pos]
  linarith

/-- Lemma 4.2 for the unshifted potential at a lower-bound block's
left endpoint. The eigenfunction has unit squared interval mass. -/
theorem waveLowerBlockLambda_positiveEigenfunction {B L : ℝ} (hL : 0 < L)
    {w : ℝ → ℝ} {V : UnitTime → ℝ → ℝ} (hV : WavePotentialHypA B w V)
    (m : ℕ) (i : Fin m) :
    ∃ ψ : WaveDirichletEigenfunction L (V (waveBlockStart m i)),
      (∫ x, (ψ.value x)^2 ∂waveIntervalMeasure L)=1 ∧
      waveIntervalRayleighForm (V (waveBlockStart m i)) ψ.dirichlet =
        waveLowerBlockLambda m i L V := by
  have hW (x : ℝ) : |V (waveBlockStart m i) x| ≤ B := by
    rw [abs_of_nonneg (hV.nonneg _ _)]
    exact hV.bounded _ _
  exact waveIntervalLambda_positiveEigenfunction hL (hV.contDiffSpace _).continuous hW

/-- The positive eigenfunction of Lemma 4.2 rescaled to interval
integral one, as used in the block projection argument. -/
theorem waveLowerBlockLambda_integralOneEigenfunction {B L : ℝ} (hL : 0 < L)
    {w : ℝ → ℝ} {V : UnitTime → ℝ → ℝ} (hV : WavePotentialHypA B w V)
    (m : ℕ) (i : Fin m) :
    ∃ ψ : WaveDirichletEigenfunction L (V (waveBlockStart m i)),
      (∫ x, ψ.value x ∂waveIntervalMeasure L)=1 := by
  obtain ⟨ψ,_,_⟩ := waveLowerBlockLambda_positiveEigenfunction hL hV m i
  let A := ∫ x, ψ.value x ∂waveIntervalMeasure L
  have hA : 0 < A := ψ.integral_pos hL
  refine ⟨ψ.scale (inv_pos.mpr hA),?_⟩
  change (∫ x, A⁻¹*ψ.value x ∂waveIntervalMeasure L)=1
  rw [integral_const_mul]
  exact inv_mul_cancel₀ hA.ne'

end SWEColored
