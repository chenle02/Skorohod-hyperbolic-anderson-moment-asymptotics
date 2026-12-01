module

public import SWEExactMomentsR6.WaveMomentFiniteness
import Mathlib.Tactic

@[expose] public section
set_option autoImplicit false

open MeasureTheory
open scoped ENNReal NNReal

namespace SWEColored

variable {α β : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The Wick class is represented by the actual Gaussian tilt. -/
theorem WaveMomentModel.wickExponential_coeFn (M : WaveMomentModel α β Ω P)
    (hG : M.IsonormalLaws) (h : FeatureSpace α β) :
    (M.wickExponential hG h : Ω → ℝ) =ᵐ[P]
      SWEGaussianTilt.tilt (M.B h : Ω → ℝ) (‖h‖₊ ^ 2) := by
  unfold WaveMomentModel.wickExponential
  exact MemLp.coeFn_toLp _

/-- Display (7.3) for every feature control on the common model. The
observable may be signed, and the paired integrand is integrable. -/
theorem WaveMomentModel.attenuatedEndpoint_gaussianHolder (M : WaveMomentModel α β Ω P)
    {hα : 0 < α} {hα₁ : α < 1} {hβ : 0 < β} {hβ₁ : β < 1}
    (hLaw : M.RescalingLaw) (hCompare : M.ExtendedMomentComparison)
    (hChaos : M.AttenuatedChaosExpansion hα hα₁ hβ hβ₁) (hG : M.IsonormalLaws)
    {R p : ℝ} (hR : 0 < R) (hp : 2 ≤ p) (h : FeatureSpace α β) :
    let U := M.endpoint (attenuatedCovariance α β p) R
    let Z := M.wickExponential hG h
    Integrable (fun ω => U ω * Z ω) P ∧
      (∫ ω, U ω * Z ω ∂P) * Real.exp (-(‖h‖ ^ 2 / (2 * (p - 1)))) ≤
        lpNorm U (ENNReal.ofReal p) P := by
  let U := M.endpoint (attenuatedCovariance α β p) R
  let Z := M.wickExponential hG h
  let z := SWEGaussianTilt.tilt (M.B h : Ω → ℝ) (‖h‖₊ ^ 2)
  let q := p / (p - 1)
  have hp1 : 1 < p := by linarith
  have hpq : p.HolderConjugate q :=
    (Real.holderConjugate_iff_eq_conjExponent hp1).mpr rfl
  have ha : (fun ω => U ω * Z ω) =ᵐ[P] fun ω => U ω * z ω :=
    (M.wickExponential_coeFn hG h).mono fun ω hw => congrArg (U ω * ·) hw
  have hU : MemLp U (ENNReal.ofReal p) P := M.attenuatedEndpoint_memLp hLaw hCompare hChaos hR hp
  obtain ⟨hi, hb⟩ := SWEGaussianTilt.pairing_lower (M.hasLaw_B hG h) hpq hU
    (rfl : (∫ ω, U ω * z ω ∂P) = ∫ ω, U ω * z ω ∂P)
  have hcost : (q - 1) * ((‖h‖₊ ^ 2 : ℝ≥0) : ℝ) / 2 =
      ‖h‖ ^ 2 / (2 * (p - 1)) := by
    simp only [q, NNReal.coe_pow, coe_nnnorm]
    field_simp [sub_ne_zero.mpr hp1.ne']
    ring
  rw [hcost] at hb
  refine ⟨hi.congr ha.symm, ?_⟩
  change (∫ ω, U ω * Z ω ∂P) * _ ≤ _
  rw [integral_congr_ae ha]
  exact (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_nonneg _)).trans hb

end SWEColored
