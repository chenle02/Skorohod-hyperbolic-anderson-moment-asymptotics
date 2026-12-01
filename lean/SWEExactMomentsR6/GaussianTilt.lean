module
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic

@[expose] public section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal
namespace SWEGaussianTilt
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

noncomputable def tilt (X : Ω → ℝ) (v : ℝ≥0) (ω : Ω) : ℝ :=
  Real.exp (X ω - (v:ℝ)/2)

theorem tilt_pos (X : Ω → ℝ) (v : ℝ≥0) (ω : Ω) : 0 < tilt X v ω := Real.exp_pos _

theorem tilt_norm_rpow (X : Ω → ℝ) (v : ℝ≥0) (q : ℝ) (ω : Ω) :
    ‖tilt X v ω‖ ^ q = Real.exp (-(q*(v:ℝ)/2)) * Real.exp (q * X ω) := by
  unfold tilt
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_mul, ← Real.exp_add]
  congr 1
  ring

theorem tilt_aestronglyMeasurable {X : Ω → ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v) μ) : AEStronglyMeasurable (tilt X v) μ := by
  exact ((hX.aemeasurable.sub_const ((v:ℝ)/2)).exp).aestronglyMeasurable

theorem tilt_norm_rpow_integrable {X : Ω → ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v) μ) (q : ℝ) :
    Integrable (fun ω => ‖tilt X v ω‖ ^ q) μ := by
  have hi : Integrable (fun ω => Real.exp (q * X ω)) μ := by
    simpa only [Function.comp_def] using hX.integrable_comp (integrable_exp_mul_gaussianReal (μ:=0) (v:=v) q)
  simpa only [tilt_norm_rpow] using hi.const_mul (Real.exp (-(q*(v:ℝ)/2)))

theorem tilt_moment {X : Ω → ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v) μ) (q : ℝ) :
    (∫ ω, ‖tilt X v ω‖ ^ q ∂μ) = Real.exp ((q^2-q)*(v:ℝ)/2) := by
  have hm : (∫ ω, Real.exp (q * X ω) ∂μ) = Real.exp ((v:ℝ)*q^2/2) := by
    simpa only [mgf, zero_mul, zero_add] using mgf_gaussianReal hX q
  simp_rw [tilt_norm_rpow]
  rw [integral_const_mul, hm, ← Real.exp_add]
  congr 1
  ring

theorem tilt_memLp {X : Ω → ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v) μ) {q : ℝ} (hq : 0 < q) :
    MemLp (tilt X v) (ENNReal.ofReal q) μ := by
  apply (integrable_norm_rpow_iff (tilt_aestronglyMeasurable hX)
    (by positivity : ENNReal.ofReal q ≠ 0) ENNReal.ofReal_ne_top).mp
  simpa only [ENNReal.toReal_ofReal hq.le] using tilt_norm_rpow_integrable hX q

theorem tilt_lpNorm {X : Ω → ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v) μ) {q : ℝ} (hq : 0 < q) :
    lpNorm (tilt X v) (ENNReal.ofReal q) μ = Real.exp ((q-1)*(v:ℝ)/2) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by positivity : ENNReal.ofReal q ≠ 0)
      ENNReal.ofReal_ne_top (tilt_aestronglyMeasurable hX),
    ENNReal.toReal_ofReal hq.le, tilt_moment hX q, ← Real.exp_mul]
  congr 1
  field_simp
  <;> ring

/-- Hölder for an actual signed observable and the actual Gaussian tilt.
The product's integrability is derived from the two MemLp facts. -/
theorem holder_pairing {X U : Ω → ℝ} {v : ℝ≥0} {p q : ℝ}
    (hX : HasLaw X (gaussianReal 0 v) μ) (hpq : p.HolderConjugate q)
    (hU : MemLp U (ENNReal.ofReal p) μ) :
    Integrable (fun ω => U ω * tilt X v ω) μ ∧
    |∫ ω, U ω * tilt X v ω ∂μ| ≤
      lpNorm U (ENNReal.ofReal p) μ * Real.exp ((q-1)*(v:ℝ)/2) := by
  have hZ := tilt_memLp hX hpq.symm.pos
  letI : ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal q) 1 := hpq.ennrealOfReal
  have hi : Integrable (fun ω => U ω * tilt X v ω) μ := hU.integrable_mul hZ
  have hh := integral_mul_norm_le_Lp_mul_Lq hpq hU hZ
  have hnU : lpNorm U (ENNReal.ofReal p) μ = (∫ ω, ‖U ω‖^p ∂μ)^(1/p) := by
    simpa only [ENNReal.toReal_ofReal hpq.nonneg, one_div] using
      lpNorm_eq_integral_norm_rpow_toReal (ne_of_gt (ENNReal.ofReal_pos.mpr hpq.pos))
        ENNReal.ofReal_ne_top hU.aestronglyMeasurable
  have hnZ : lpNorm (tilt X v) (ENNReal.ofReal q) μ = (∫ ω, ‖tilt X v ω‖^q ∂μ)^(1/q) := by
    simpa only [ENNReal.toReal_ofReal hpq.symm.nonneg, one_div] using
      lpNorm_eq_integral_norm_rpow_toReal (ne_of_gt (ENNReal.ofReal_pos.mpr hpq.symm.pos))
        ENNReal.ofReal_ne_top hZ.aestronglyMeasurable
  rw [← hnU, ← hnZ] at hh
  refine ⟨hi, ?_⟩
  calc
    |∫ ω, U ω * tilt X v ω ∂μ| = ‖∫ ω, U ω * tilt X v ω ∂μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ ω, ‖U ω * tilt X v ω‖ ∂μ := norm_integral_le_integral_norm _
    _ = ∫ ω, ‖U ω‖ * ‖tilt X v ω‖ ∂μ := by simp only [norm_mul]
    _ ≤ lpNorm U (ENNReal.ofReal p) μ * lpNorm (tilt X v) (ENNReal.ofReal q) μ := hh
    _ = lpNorm U (ENNReal.ofReal p) μ * Real.exp ((q-1)*(v:ℝ)/2) := by
      rw [tilt_lpNorm hX hpq.symm.pos]

/-- The lower estimate uses the absolute pairing; no sign assumption on U. -/
theorem pairing_lower {X U : Ω → ℝ} {v : ℝ≥0} {p q V : ℝ}
    (hX : HasLaw X (gaussianReal 0 v) μ) (hpq : p.HolderConjugate q)
    (hU : MemLp U (ENNReal.ofReal p) μ)
    (hpair : (∫ ω, U ω * tilt X v ω ∂μ) = V) :
    Integrable (fun ω => U ω * tilt X v ω) μ ∧
    |V| * Real.exp (-((q-1)*(v:ℝ)/2)) ≤ lpNorm U (ENNReal.ofReal p) μ := by
  obtain ⟨hi, hb⟩ := holder_pairing hX hpq hU
  rw [hpair] at hb
  refine ⟨hi, ?_⟩
  have h := mul_le_mul_of_nonneg_right hb (Real.exp_nonneg (-((q-1)*(v:ℝ)/2)))
  simpa only [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] using h

/-- The actual p-normalized Gaussian variance gives a cost independent of p. -/
theorem normalized_tilt_consumer {X U : Ω → ℝ} {v : ℝ≥0} {p R s V : ℝ}
    (hp : 2 ≤ p) (hR : 0 < R)
    (hv : (v:ℝ) = R*(p-1)*s^2)
    (hX : HasLaw X (gaussianReal 0 v) μ)
    (hU : MemLp U (ENNReal.ofReal p) μ)
    (hpair : (∫ ω, U ω * tilt X v ω ∂μ) = V) (hV : 0 < V) :
    MemLp (tilt X v) (ENNReal.ofReal (p/(p-1))) μ ∧
    lpNorm (tilt X v) (ENNReal.ofReal (p/(p-1))) μ = Real.exp (R*s^2/2) ∧
    Integrable (fun ω => U ω * tilt X v ω) μ ∧
    V * Real.exp (-R*s^2/2) ≤ lpNorm U (ENNReal.ofReal p) μ := by
  have hp1 : 1 < p := by linarith
  have hpq : p.HolderConjugate (p/(p-1)) :=
    (Real.holderConjugate_iff_eq_conjExponent hp1).mpr rfl
  have hc : (p/(p-1)-1)*(v:ℝ)/2 = R*s^2/2 := by
    rw [hv]
    field_simp [ne_of_gt (show 0 < p-1 by linarith)]
    <;> ring
  have hn := tilt_lpNorm hX hpq.symm.pos
  rw [hc] at hn
  obtain ⟨hi, hb⟩ := pairing_lower hX hpq hU hpair
  rw [hc, abs_of_pos hV] at hb
  refine ⟨tilt_memLp hX hpq.symm.pos, hn, hi, ?_⟩
  convert hb using 1 <;> congr 2 <;> ring

end SWEGaussianTilt
