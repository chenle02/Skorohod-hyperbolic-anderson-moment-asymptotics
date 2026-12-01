module

public import SWEExactMomentsR6.WaveCutoffTail
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Tactic

@[expose] public section
set_option autoImplicit false

open MeasureTheory Set SWER5
open scoped ENNReal

namespace SWEColored

/-- Increasing the positive integer cutoff enlarges the feature band. -/
theorem cutoffFeatureSet_mono {N M : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) :
    cutoffFeatureSet N ⊆ cutoffFeatureSet M := by
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hN)
  have hNM' : (N : ℝ) ≤ M := by exact_mod_cast hNM
  have hb := Icc_subset_Icc (one_div_le_one_div_of_le hNpos hNM') hNM'
  intro e he
  exact ⟨hb he.1, hb he.2⟩

/-- The feature measure restricted to the actual two scale bands. -/
noncomputable def cutoffFeatureMeasure (α β : ℝ) (N : ℕ) : Measure FeatureIndex :=
  (featureMeasure α β).restrict (cutoffFeatureSet N)

/-- The paper's real cutoff Hilbert space. -/
noncomputable abbrev CutoffFeatureSpace (α β : ℝ) (N : ℕ) :=
  Lp ℝ 2 (cutoffFeatureMeasure α β N)

/-- The original class in the cutoff objective consists of all
almost-everywhere nonnegative cutoff L² controls. -/
def PositiveCutoffControl (α β : ℝ) (N : ℕ) :=
  {f : CutoffFeatureSpace α β N // 0 ≤ᵐ[cutoffFeatureMeasure α β N] (f : FeatureIndex → ℝ)}

/-- The zero control witnesses nonemptiness of the actual cutoff class. -/
noncomputable def zeroCutoffControl (α β : ℝ) (N : ℕ) : PositiveCutoffControl α β N := by
  refine ⟨0, ?_⟩
  filter_upwards [Lp.coeFn_zero ℝ 2 (cutoffFeatureMeasure α β N)] with e he
  rw [he]

/-- A cutoff control extended by zero is square integrable in the full space. -/
theorem cutoffControl_indicator_memLp {α β : ℝ} {N : ℕ}
    (f : CutoffFeatureSpace α β N) :
    MemLp ((cutoffFeatureSet N).indicator (f : FeatureIndex → ℝ)) 2 (featureMeasure α β) :=
  (memLp_indicator_iff_restrict (measurableSet_cutoffFeatureSet N).nullMeasurableSet).2 (Lp.memLp f)

/-- Extension by zero sends a cutoff class to the full feature space. -/
noncomputable def cutoffControlExtend {α β : ℝ} {N : ℕ} (f : CutoffFeatureSpace α β N) :
    FeatureSpace α β :=
  (cutoffControl_indicator_memLp f).toLp ((cutoffFeatureSet N).indicator (f : FeatureIndex → ℝ))

theorem cutoffControlExtend_coeFn {α β : ℝ} {N : ℕ} (f : CutoffFeatureSpace α β N) :
    (cutoffControlExtend f : FeatureIndex → ℝ) =ᵐ[featureMeasure α β]
      (cutoffFeatureSet N).indicator (f : FeatureIndex → ℝ) :=
  (cutoffControl_indicator_memLp f).coeFn_toLp

/-- Extension by zero preserves the exact L² cost of the cutoff control. -/
theorem cutoffControlExtend_norm {α β : ℝ} {N : ℕ} (f : CutoffFeatureSpace α β N) :
    ‖cutoffControlExtend f‖ = ‖f‖ := by
  rw [cutoffControlExtend, Lp.norm_toLp, eLpNorm_indicator_eq_eLpNorm_restrict
    (measurableSet_cutoffFeatureSet N).nullMeasurableSet]
  rfl

theorem cutoffControlExtend_nonneg {α β : ℝ} {N : ℕ} (f : PositiveCutoffControl α β N) :
    0 ≤ᵐ[featureMeasure α β] (cutoffControlExtend f.val : FeatureIndex → ℝ) := by
  have hf := (ae_restrict_iff' (measurableSet_cutoffFeatureSet N)).1 f.property
  filter_upwards [cutoffControlExtend_coeFn f.val, hf] with e he h
  rw [he]
  by_cases H : e ∈ cutoffFeatureSet N
  · rw [indicator_of_mem H]
    exact h H
  · rw [indicator_of_notMem H]
    exact le_rfl

/-- The pointwise mixed derivative of the actual feature in (5.2). -/
noncomputable def cutoffFeatureDerivative (j k : ℕ) (t : UnitTime) (x : ℝ) (e : FeatureIndex) : ℝ :=
  iteratedDeriv j (gaussianFeature e.1.1) ((t : ℝ) - e.1.2) *
    iteratedDeriv k (gaussianFeature e.2.1) (x - e.2.2)

theorem cutoffFeatureDerivative_zero_zero (t : UnitTime) (x : ℝ) :
    cutoffFeatureDerivative 0 0 t x = featureKernel (⟨t.val, t.property.1⟩, x) := by
  funext e
  simp only [cutoffFeatureDerivative, iteratedDeriv_zero, featureKernel]

/-- The constant C_{j,k,N}² from Lemma 5.3, in terms of the one-dimensional
unit-scale derivative integrals and the two scale integrals. -/
noncomputable def cutoffFeatureDerivativeNormSq (α β : ℝ) (N j k : ℕ) : ℝ :=
  let C (m : ℕ) := ∫ y : ℝ, |iteratedDeriv m (gaussianFeature 1) y| ^ 2
  let S (ρ : ℝ) (m : ℕ) :=
    ∫ a in Icc (1 / (N : ℝ)) (N : ℝ),
      a ^ m * (a ^ (ρ / 2 - 1) / Real.Gamma (ρ / 2))
  C j * C k * S β j * S α k

/-- Lemma 5.3 and (5.2) hold at every observation point and for every mixed
derivative, with the exact cutoff product norm. -/
def CutoffFeatureDerivativeNorms : Prop :=
  ∀ (α β : ℝ), α ∈ Ioo (0 : ℝ) 1 → β ∈ Ioo (0 : ℝ) 1 →
    ∀ (N : ℕ), 2 ≤ N → ∀ (j k : ℕ) (t : UnitTime) (x : ℝ),
      ∃ h : MemLp (cutoffFeatureDerivative j k t x) 2 (cutoffFeatureMeasure α β N),
        ‖h.toLp (cutoffFeatureDerivative j k t x)‖ ^ 2 = cutoffFeatureDerivativeNormSq α β N j k

/-- The literal cutoff potential (5.1) on the actual restricted feature measure. -/
noncomputable def cutoffFeaturePotential (α β : ℝ) (N : ℕ) (f : CutoffFeatureSpace α β N)
    (t : UnitTime) (x : ℝ) : ℝ :=
  ∫ e, featureKernel (⟨t.val, t.property.1⟩, x) e * f e ∂cutoffFeatureMeasure α β N

/-- A nonnegative cutoff control gives a nonnegative actual potential. -/
theorem cutoffFeaturePotential_nonneg {α β : ℝ} {N : ℕ} (f : PositiveCutoffControl α β N)
    (t : UnitTime) (x : ℝ) :
    0 ≤ cutoffFeaturePotential α β N f.val t x := by
  apply integral_nonneg_of_ae
  filter_upwards [f.property] with e he
  have ha : 0 < (e.1.1 : ℝ) := e.1.1.property
  have hb : 0 < (e.2.1 : ℝ) := e.2.1.property
  apply mul_nonneg _ he
  unfold featureKernel gaussianFeature
  positivity

/-- With the cutoff class extended by zero, the same potential is its full
feature integral. -/
theorem cutoffFeaturePotential_eq_extend {α β : ℝ} {N : ℕ} (f : CutoffFeatureSpace α β N)
    (t : UnitTime) (x : ℝ) :
    cutoffFeaturePotential α β N f t x =
      ∫ e, featureKernel (⟨t.val, t.property.1⟩, x) e * cutoffControlExtend f e ∂featureMeasure α β := by
  let K := featureKernel (⟨t.val, t.property.1⟩, x)
  unfold cutoffFeaturePotential cutoffFeatureMeasure
  rw [← integral_indicator (measurableSet_cutoffFeatureSet N)]
  apply integral_congr_ae
  filter_upwards [cutoffControlExtend_coeFn f] with e he
  change (cutoffFeatureSet N).indicator (fun z => K z * f z) e = K e * cutoffControlExtend f e
  rw [he]
  by_cases hs : e ∈ cutoffFeatureSet N <;> simp [hs]

/-- The degree-zero case of (5.2) supplies an L² representative of the
actual observation feature in the cutoff space. -/
theorem cutoffFeatureKernel_memLp {α β : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hβ : β ∈ Ioo (0 : ℝ) 1) (hNorms : CutoffFeatureDerivativeNorms)
    {N : ℕ} (hN : 2 ≤ N) (t : UnitTime) (x : ℝ) :
    ∃ h : MemLp (featureKernel (⟨t.val, t.property.1⟩, x)) 2 (cutoffFeatureMeasure α β N),
      ‖h.toLp (featureKernel (⟨t.val, t.property.1⟩, x))‖ ^ 2 =
        cutoffFeatureDerivativeNormSq α β N 0 0 := by
  simpa only [cutoffFeatureDerivative_zero_zero] using hNorms α β hα hβ N hN 0 0 t x

/-- The cutoff potential is the real cutoff-space inner product with the
observation feature. -/
theorem cutoffFeaturePotential_eq_inner {α β : ℝ} {N : ℕ}
    (f : CutoffFeatureSpace α β N) (t : UnitTime) (x : ℝ)
    (hK : MemLp (featureKernel (⟨t.val, t.property.1⟩, x)) 2 (cutoffFeatureMeasure α β N)) :
    cutoffFeaturePotential α β N f t x =
      @inner ℝ _ _ (hK.toLp (featureKernel (⟨t.val, t.property.1⟩, x))) f := by
  let K := featureKernel (⟨t.val, t.property.1⟩, x)
  let k : CutoffFeatureSpace α β N := hK.toLp K
  change cutoffFeaturePotential α β N f t x = @inner ℝ _ _ k f
  rw [cutoffFeaturePotential, L2.inner_def]
  simp only [RCLike.inner_apply, conj_trivial]
  apply integral_congr_ae
  filter_upwards [hK.coeFn_toLp] with e he
  change K e * f e = f e * k e
  rw [show k e = K e from he, mul_comm]

/-- The concrete Cauchy–Schwarz estimate (5.8), using the degree-zero
case of the named cutoff derivative norm identity. -/
theorem cutoffFeaturePotential_abs_le {α β : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hβ : β ∈ Ioo (0 : ℝ) 1) (hNorms : CutoffFeatureDerivativeNorms) {N : ℕ} (hN : 2 ≤ N)
    (f : CutoffFeatureSpace α β N) (t : UnitTime) (x : ℝ) :
    |cutoffFeaturePotential α β N f t x| ≤
      Real.sqrt (cutoffFeatureDerivativeNormSq α β N 0 0) * ‖f‖ := by
  let K := featureKernel (⟨t.val, t.property.1⟩, x)
  obtain ⟨hK, hnorm⟩ := cutoffFeatureKernel_memLp hα hβ hNorms hN t x
  let k : CutoffFeatureSpace α β N := hK.toLp K
  have he : cutoffFeaturePotential α β N f t x = @inner ℝ _ _ k f :=
    cutoffFeaturePotential_eq_inner f t x hK
  have hk : ‖k‖ = Real.sqrt (cutoffFeatureDerivativeNormSq α β N 0 0) := by
    rw [← hnorm, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
  rw [he, ← hk]
  exact abs_real_inner_le_norm k f

/-- Two controls on the same cutoff band have uniformly close potentials
when their cutoff-space L² classes are close. -/
theorem cutoffFeaturePotential_sub_abs_le {α β : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hβ : β ∈ Ioo (0 : ℝ) 1) (hNorms : CutoffFeatureDerivativeNorms) {N : ℕ} (hN : 2 ≤ N)
    (f g : CutoffFeatureSpace α β N) (t : UnitTime) (x : ℝ) :
    |cutoffFeaturePotential α β N f t x - cutoffFeaturePotential α β N g t x| ≤
      Real.sqrt (cutoffFeatureDerivativeNormSq α β N 0 0) * ‖f - g‖ := by
  obtain ⟨hK, _⟩ := cutoffFeatureKernel_memLp hα hβ hNorms hN t x
  have he : cutoffFeaturePotential α β N (f - g) t x =
      cutoffFeaturePotential α β N f t x - cutoffFeaturePotential α β N g t x := by
    rw [cutoffFeaturePotential_eq_inner (f - g) t x hK,
      cutoffFeaturePotential_eq_inner f t x hK, cutoffFeaturePotential_eq_inner g t x hK, inner_sub_right]
  rw [← he]
  exact cutoffFeaturePotential_abs_le hα hβ hNorms hN (f - g) t x

/-- The control objective in Theorem 5.2 on the actual cutoff space. -/
noncomputable def cutoffControlObjective (α β : ℝ) (N : ℕ)
    (f : PositiveCutoffControl α β N) : ℝ :=
  spatialPhi (cutoffFeaturePotential α β N f.val) - ‖f.val‖ ^ 2 / 2

theorem cutoffControlObjective_zero (α β : ℝ) (N : ℕ) :
    cutoffControlObjective α β N (zeroCutoffControl α β N) = 0 := by
  have hV : cutoffFeaturePotential α β N (zeroCutoffControl α β N).val = fun _ _ => 0 := by
    funext t x
    unfold cutoffFeaturePotential
    calc
      _ = ∫ _ : FeatureIndex, (0 : ℝ) ∂cutoffFeatureMeasure α β N := by
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_zero ℝ 2 (cutoffFeatureMeasure α β N)] with e he
        change featureKernel (⟨t.val, t.property.1⟩, x) e * (0 : CutoffFeatureSpace α β N) e = 0
        rw [he, Pi.zero_apply, mul_zero]
      _ = 0 := by simp
  have hΛ : spatialLambda (fun _ : ℝ => 0) = 0 :=
    le_antisymm
      (spatialLambda_le _ 0 measurable_const (by simp))
      (spatialLambda_nonneg _ 0 measurable_const (by simp) (by simp))
  rw [cutoffControlObjective, hV, spatialPhi]
  simp [zeroCutoffControl, hΛ]

theorem cutoffControlObjective_range_nonempty (α β : ℝ) (N : ℕ) :
    (Set.range (cutoffControlObjective α β N)).Nonempty :=
  ⟨_, Set.mem_range_self (zeroCutoffControl α β N)⟩

/-- The actual D_N of Theorem 5.2, with boundedness of its range supplied
before taking the real supremum. -/
noncomputable def cutoffVariationalConstant (α β : ℝ) (N : ℕ)
    (_hbounded : BddAbove (Set.range (cutoffControlObjective α β N))) : ℝ :=
  sSup (Set.range (cutoffControlObjective α β N))

/-- The named premise for Theorem 5.2, in its eventual form for each
fixed integer cutoff. The bounded-range proof supplies the definition of D_N. -/
def FixedCutoffUpper : Prop :=
  ∀ (α β : ℝ), α ∈ Ioo (0 : ℝ) 1 → β ∈ Ioo (0 : ℝ) 1 →
    ∀ (N : ℕ), 2 ≤ N →
      ∀ hbounded : BddAbove (Set.range (cutoffControlObjective α β N)),
        ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
          Real.log (pairingMomentSeries R (cutoffCovariance α β N)).toReal / (2 * R) ≤
            cutoffVariationalConstant α β N hbounded + ε

end SWEColored
