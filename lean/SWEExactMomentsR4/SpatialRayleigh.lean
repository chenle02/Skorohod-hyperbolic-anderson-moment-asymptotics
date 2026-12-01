module

public import SWEExactMomentsR4.Variational
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Comap
import Mathlib.Tactic

@[expose] public section
set_option autoImplicit false

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace SWEColored

/-- Testing against every compactly supported smooth function expresses the
distributional derivative on the real line. -/
def IsWeakSpatialDerivative (g dg : ℝ → ℝ) : Prop :=
  ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ x, g x * deriv φ x) = - ∫ x, dg x * φ x

/-- Representatives of real H¹ functions of L² norm one, together with
representatives of their L² weak derivatives. -/
structure SpatialTest where
  value : ℝ → ℝ
  derivative : ℝ → ℝ
  value_memLp : MemLp value 2 volume
  derivative_memLp : MemLp derivative 2 volume
  weakDerivative : IsWeakSpatialDerivative value derivative
  normalized : (∫ x, (value x) ^ 2) = 1

/-- The kinetic term is the squared L² norm of the weak derivative. -/
noncomputable def SpatialTest.kinetic (g : SpatialTest) : ℝ :=
  ∫ x, (g.derivative x) ^ 2

theorem SpatialTest.kinetic_nonneg (g : SpatialTest) : 0 ≤ g.kinetic :=
  integral_nonneg fun _ => sq_nonneg _

/-- Broad, rescaled smooth bumps give normalized tests of arbitrarily small
kinetic energy on the whole real line. -/
theorem exists_spatialTest_kinetic_le (ε : ℝ) (hε : 0 < ε) :
    ∃ g : SpatialTest, g.kinetic ≤ ε := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  have hb0 : b 0 = 1 := b.one_of_mem_closedBall (by simp [b])
  have hb : ContDiff ℝ ∞ (b : ℝ → ℝ) := b.contDiff
  let A : ℝ := ∫ x : ℝ, (b x) ^ 2
  let B : ℝ := ∫ x : ℝ, (deriv b x) ^ 2
  have hA : 0 < A := by
    refine integral_pos_of_integrable_nonneg_nonzero (x := (0 : ℝ))
      (hb.continuous.pow 2) ?_ (fun x => sq_nonneg (b x)) ?_
    · exact ((hb.continuous.memLp_of_hasCompactSupport b.hasCompactSupport :
        MemLp (b : ℝ → ℝ) 2 volume)).integrable_sq
    · simp [hb0]
  have hB : 0 ≤ B := integral_nonneg fun x => sq_nonneg (deriv b x)
  let r : ℝ := min 1 (ε / (B / A + 1))
  have hratio : 0 ≤ B / A := div_nonneg hB hA.le
  have hdenom : 0 < B / A + 1 := by positivity
  have hr : 0 < r := lt_min (by norm_num) (div_pos hε hdenom)
  have hr1 : r ≤ 1 := min_le_left _ _
  have hrbound : r * (B / A + 1) ≤ ε :=
    (le_div_iff₀ hdenom).1 (min_le_right _ _)
  let c : ℝ := Real.sqrt (r / A)
  have hc : c ^ 2 = r / A := Real.sq_sqrt (div_nonneg hr.le hA.le)
  let g : ℝ → ℝ := fun x => c * b (r * x)
  have hdil : ContDiff ℝ ∞ (fun x : ℝ => r * x) := contDiff_const.mul contDiff_id
  have hg : ContDiff ℝ ∞ g := contDiff_const.mul (hb.comp hdil)
  have hcomp : HasCompactSupport (fun x : ℝ => b (r * x)) :=
    b.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft₀ r hr.ne')
  have hgcs : HasCompactSupport g := by
    exact hcomp.mul_left
  have hderiv (x : ℝ) : deriv g x = c * (r * deriv b (r * x)) := by
    have hbderiv := ((hb.differentiable (by simp)) (r * x)).hasDerivAt
    have hlinear : HasDerivAt (fun y : ℝ => r * y) r x := by
      simpa only [id, mul_one] using (hasDerivAt_id x).const_mul r
    have h : HasDerivAt g (c * (deriv b (r * x) * r)) x :=
      (hbderiv.comp x hlinear).const_mul c
    rw [h.deriv, mul_comm (deriv b (r * x)) r]
  have hgderiv := hg.continuous_deriv (by simp)
  have hnorm : (∫ x, (g x) ^ 2) = 1 := by
    have heq (x : ℝ) : (g x) ^ 2 = c ^ 2 * (fun y : ℝ => (b y) ^ 2) (r * x) := by
      simp [g, mul_pow]
    simp_rw [heq]
    rw [integral_const_mul, Measure.integral_comp_mul_left (fun y : ℝ => (b y) ^ 2) r,
      abs_of_pos (inv_pos.mpr hr), smul_eq_mul, hc]
    change r / A * (r⁻¹ * A) = 1
    field_simp
  have hweak : IsWeakSpatialDerivative g (deriv g) := by
    intro φ hφ hφcs
    have hdφ := hφ.continuous_deriv (by simp)
    exact integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun x _ => ((hg.differentiable (by simp)) x).hasDerivAt)
      (fun x _ => ((hφ.differentiable (by simp)) x).hasDerivAt)
      ((hg.continuous.mul hdφ).integrable_of_hasCompactSupport hgcs.mul_right)
      ((hgderiv.mul hφ.continuous).integrable_of_hasCompactSupport hφcs.mul_left)
      ((hg.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hgcs.mul_right)
  refine ⟨⟨g, deriv g, hg.continuous.memLp_of_hasCompactSupport hgcs,
    hgderiv.memLp_of_hasCompactSupport hgcs.deriv, hweak, hnorm⟩, ?_⟩
  change (∫ x, (deriv g x) ^ 2) ≤ ε
  have heq (x : ℝ) : (deriv g x) ^ 2 =
      (c ^ 2 * r ^ 2) * (fun y : ℝ => (deriv b y) ^ 2) (r * x) := by
    rw [hderiv]
    ring
  simp_rw [heq]
  rw [integral_const_mul, Measure.integral_comp_mul_left (fun y : ℝ => (deriv b y) ^ 2) r,
    abs_of_pos (inv_pos.mpr hr), smul_eq_mul, hc]
  change (r / A * r ^ 2) * (r⁻¹ * B) ≤ ε
  have he : (r / A * r ^ 2) * (r⁻¹ * B) = r ^ 2 * (B / A) := by
    field_simp
  rw [he]
  calc
    r ^ 2 * (B / A) ≤ r * (B / A) :=
      mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hr.le (sub_nonneg.2 hr1)]) hratio
    _ ≤ r * (B / A + 1) := by gcongr; linarith
    _ ≤ ε := hrbound

theorem spatialTest_nonempty : Nonempty SpatialTest :=
  let ⟨g, _⟩ := exists_spatialTest_kinetic_le 1 zero_lt_one
  ⟨g⟩

/-- The infimum of the kinetic energy on the L²-unit Sobolev sphere is zero. -/
theorem spatialKinetic_sInf : sInf (Set.range SpatialTest.kinetic) = 0 := by
  have hbelow : BddBelow (Set.range SpatialTest.kinetic) :=
    ⟨0, by rintro _ ⟨g, rfl⟩; exact g.kinetic_nonneg⟩
  have := spatialTest_nonempty
  apply le_antisymm
  · by_contra! h
    obtain ⟨g, hg⟩ :=
      exists_spatialTest_kinetic_le (sInf (Set.range SpatialTest.kinetic) / 2) (by linarith)
    have hmin : sInf (Set.range SpatialTest.kinetic) ≤ g.kinetic :=
      csInf_le hbelow ⟨g, rfl⟩
    linarith
  · exact le_csInf (Set.range_nonempty _) (by rintro _ ⟨g, rfl⟩; exact g.kinetic_nonneg)

/-- The Rayleigh values for a bounded measurable potential are bounded above. -/
theorem spatialRayleigh_bddAbove (V : ℝ → ℝ) (B : ℝ) (hV : Measurable V)
    (hB : ∀ x, |V x| ≤ B) :
    BddAbove (Set.range (fun g : SpatialTest =>
      SWEExactMomentsR4.Variational.form volume g.value g.kinetic V)) :=
  SWEExactMomentsR4.Variational.forms_bddAbove volume SpatialTest.value SpatialTest.kinetic V B
    SpatialTest.value_memLp SpatialTest.normalized SpatialTest.kinetic_nonneg
    hV.aestronglyMeasurable (Filter.Eventually.of_forall hB)

/-- The spatial spectral value in (1.14), with L² normalization and the
full squared norm of the weak derivative as kinetic term. -/
noncomputable def spatialLambda (V : ℝ → ℝ) : ℝ :=
  SWEExactMomentsR4.Variational.rayleigh volume SpatialTest.value SpatialTest.kinetic V

theorem spatialLambda_le (V : ℝ → ℝ) (B : ℝ) (hV : Measurable V)
    (hB : ∀ x, |V x| ≤ B) : spatialLambda V ≤ B := by
  have := spatialTest_nonempty
  exact SWEExactMomentsR4.Variational.rayleigh_le volume SpatialTest.value SpatialTest.kinetic V B
    SpatialTest.value_memLp SpatialTest.normalized SpatialTest.kinetic_nonneg
    hV.aestronglyMeasurable (Filter.Eventually.of_forall hB)

/-- Bounded nonnegative potentials have nonnegative spectral values. -/
theorem spatialLambda_nonneg (V : ℝ → ℝ) (B : ℝ) (hV : Measurable V)
    (hB : ∀ x, |V x| ≤ B) (hV0 : ∀ x, 0 ≤ V x) : 0 ≤ spatialLambda V := by
  have := spatialTest_nonempty
  exact SWEExactMomentsR4.Variational.rayleigh_nonneg volume SpatialTest.value SpatialTest.kinetic V B
    SpatialTest.value_memLp SpatialTest.normalized SpatialTest.kinetic_nonneg
    exists_spatialTest_kinetic_le hV.aestronglyMeasurable
    (Filter.Eventually.of_forall hB) (Filter.Eventually.of_forall hV0)

/-- Spatial supremum-norm differences control the difference of the spectral values. -/
theorem spatialLambda_lipschitz (V W : ℝ → ℝ) (BV BW d : ℝ)
    (hV : Measurable V) (hW : Measurable W) (hBV : ∀ x, |V x| ≤ BV)
    (hBW : ∀ x, |W x| ≤ BW) (hd : ∀ x, |V x - W x| ≤ d) :
    |spatialLambda V - spatialLambda W| ≤ d := by
  have := spatialTest_nonempty
  exact SWEExactMomentsR4.Variational.rayleigh_lipschitz
    volume SpatialTest.value SpatialTest.kinetic V W BV BW d
    SpatialTest.value_memLp SpatialTest.normalized SpatialTest.kinetic_nonneg
    hV.aestronglyMeasurable (Filter.Eventually.of_forall hBV)
    hW.aestronglyMeasurable (Filter.Eventually.of_forall hBW) (Filter.Eventually.of_forall hd)

/-- The unit time interval with its inherited topology. -/
abbrev UnitTime := Set.Icc (0 : ℝ) 1

/-- The uniform-in-space time modulus of Hypothesis A implies continuity of
the time-dependent Rayleigh value. -/
theorem spatialLambda_continuous_in_time (V : UnitTime → ℝ → ℝ) (B : ℝ)
    (hV : ∀ t, Measurable (V t)) (hB : ∀ t x, |V t x| ≤ B)
    (hmod : ∀ t₀ ε, 0 < ε → ∃ δ > 0, ∀ t, dist t t₀ < δ →
      ∀ x, |V t x - V t₀ x| ≤ ε) :
    Continuous (fun t => spatialLambda (V t)) := by
  refine continuous_iff_continuousAt.2 fun t₀ => Metric.continuousAt_iff.2 ?_
  intro ε hε
  obtain ⟨δ, hδ, hδbound⟩ := hmod t₀ (ε / 2) (by linarith)
  refine ⟨δ, hδ, fun t ht => ?_⟩
  rw [Real.dist_eq]
  exact (spatialLambda_lipschitz (V t) (V t₀) B B (ε / 2)
    (hV t) (hV t₀) (hB t) (hB t₀) (hδbound t ht)).trans_lt (by linarith)

/-- Under the time modulus, the spectral function is measurable. -/
theorem spatialLambda_measurable_in_time (V : UnitTime → ℝ → ℝ) (B : ℝ)
    (hV : ∀ t, Measurable (V t)) (hB : ∀ t x, |V t x| ≤ B)
    (hmod : ∀ t₀ ε, 0 < ε → ∃ δ > 0, ∀ t, dist t t₀ < δ →
      ∀ x, |V t x - V t₀ x| ≤ ε) :
    Measurable (fun t => spatialLambda (V t)) :=
  (spatialLambda_continuous_in_time V B hV hB hmod).measurable

/-- The growth functional in (1.13), integrated over the unit interval. -/
noncomputable def spatialPhi (V : UnitTime → ℝ → ℝ) : ℝ :=
  ∫ t, Real.sqrt (spatialLambda (V t)) ∂((volume : Measure ℝ).comap Subtype.val)

/-- The growth functional has a genuine integrable square-root integrand
under the spatial bound and time modulus. -/
theorem spatialPhi_integrable (V : UnitTime → ℝ → ℝ) (B : ℝ)
    (hV : ∀ t, Measurable (V t)) (hB : ∀ t x, |V t x| ≤ B)
    (hmod : ∀ t₀ ε, 0 < ε → ∃ δ > 0, ∀ t, dist t t₀ < δ →
      ∀ x, |V t x - V t₀ x| ≤ ε) :
    Integrable (fun t => Real.sqrt (spatialLambda (V t)))
      ((volume : Measure ℝ).comap Subtype.val) := by
  have : CompactSpace UnitTime := isCompact_iff_compactSpace.mp isCompact_Icc
  have : IsFiniteMeasureOnCompacts ((volume : Measure ℝ).comap (Subtype.val : UnitTime → ℝ)) :=
    IsFiniteMeasureOnCompacts.comap' volume continuous_subtype_val
      (MeasurableEmbedding.subtype_coe measurableSet_Icc)
  exact (Real.continuous_sqrt.comp
    (spatialLambda_continuous_in_time V B hV hB hmod)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

end SWEColored
