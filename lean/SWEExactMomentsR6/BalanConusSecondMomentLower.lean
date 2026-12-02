module

public import SWEExactMomentsR6.BalanConusSeriesLower
public import SWEExactMomentsR6.WaveMomentPositivity
import Mathlib.Tactic

@[expose] public section
set_option autoImplicit false

open MeasureTheory
open scoped ENNReal

namespace SWEColored

variable {α β : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The specialized second-moment lower bound in dimension one with
0 < α, β < 1, initial data (1,0), and intensity θ = H(2H−1).
The deduction from the ordered pairing series uses three model premises:
rescaling, the attenuated endpoint chaos expansion, and Wiener isometry. -/
theorem WaveMomentModel.balanConusSecondMomentLower (M : WaveMomentModel α β Ω P)
    {hα : 0 < α} {hα₁ : α < 1} {hβ : 0 < β} {hβ₁ : β < 1}
    (hLaw : M.RescalingLaw) (hChaos : M.AttenuatedChaosExpansion hα hα₁ hβ hβ₁)
    (hW : M.WienerIsometry) : M.BalanConusSecondMomentLower := by
  intro _ _ _ _
  obtain ⟨γ, hγ, hbound⟩ := balanConus_pairingMomentSeries_exp_lower hα hα₁ hβ
  let θ := balanConusIntensity β
  let κ := 3 - α
  let δ := 4 - α - β
  have hθ : 0 < θ := balanConusIntensity_pos hβ₁
  refine ⟨1 / 2, γ * θ ^ κ⁻¹, by norm_num,
    mul_pos hγ (Real.rpow_pos_of_pos hθ _), fun t ht x => ?_⟩
  let R := θ ^ κ⁻¹ * t ^ (δ / κ)
  have hR : 0 < R := mul_pos (Real.rpow_pos_of_pos hθ _) (Real.rpow_pos_of_pos ht _)
  let U := M.endpoint (coloredCovariance α β) R
  have hU : MemLp U 2 P := (M.fullChaosExpansion hChaos hR).1
  have hsq : Integrable (fun ω => |U ω| ^ (2 : ℕ)) P := by
    simpa only [sq_abs] using hU.integrable_sq
  have hnonneg : 0 ≤ᵐ[P] fun ω => |U ω| ^ (2 : ℕ) :=
    Filter.Eventually.of_forall fun ω => sq_nonneg (|U ω|)
  have he : (∫⁻ ω, ENNReal.ofReal (|U ω| ^ (2 : ℕ)) ∂P) =
      pairingMomentSeries R (coloredCovariance α β) :=
    M.fullSecondMoment_eq_pairingMomentSeries hChaos hW hR
  have hfinite : pairingMomentSeries R (coloredCovariance α β) ≠ ∞ := by
    rw [← he, ← ofReal_integral_eq_lintegral_ofReal hsq hnonneg]
    exact ENNReal.ofReal_ne_top
  have hlower : 1 / 2 * Real.exp (γ * R) ≤ ∫ ω, |U ω| ^ (2 : ℕ) ∂P := by
    rw [integral_eq_lintegral_of_nonneg_ae hnonneg hsq.aestronglyMeasurable, he]
    exact (ENNReal.ofReal_le_iff_le_toReal hfinite).mp (hbound R hR)
  have hmap : Measure.map (M.u θ t x) P = Measure.map U P := by
    have h := hLaw θ 2 t x hθ le_rfl ht
    rw [attenuatedCovariance_two, SWER6Limits.physicalRadius_factor θ κ δ t 2 hθ ht le_rfl] at h
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num, Real.one_rpow, mul_one, U, R] using h
  have htest : Continuous (fun y : ℝ => |y| ^ (2 : ℕ)) := continuous_abs.pow 2
  have hsqLaw : Integrable (fun y : ℝ => |y| ^ (2 : ℕ)) (Measure.map U P) :=
    (integrable_map_measure htest.aestronglyMeasurable (M.endpoint_measurable _ _).aemeasurable).2 hsq
  have hsqPhysicalLaw : Integrable (fun y : ℝ => |y| ^ (2 : ℕ)) (Measure.map (M.u θ t x) P) := by
    rw [hmap]
    exact hsqLaw
  have hmoment : (∫ ω, |M.u θ t x ω| ^ (2 : ℕ) ∂P) = ∫ ω, |U ω| ^ (2 : ℕ) ∂P := by
    calc
      _ = ∫ y : ℝ, |y| ^ (2 : ℕ) ∂Measure.map (M.u θ t x) P :=
        (integral_map (M.u_measurable θ t x).aemeasurable hsqPhysicalLaw.aestronglyMeasurable).symm
      _ = ∫ y : ℝ, |y| ^ (2 : ℕ) ∂Measure.map U P := by rw [hmap]
      _ = _ := integral_map (M.endpoint_measurable _ _).aemeasurable hsqLaw.aestronglyMeasurable
  rw [balanConus_timeExponent, hmoment]
  change 1 / 2 * Real.exp ((γ * θ ^ κ⁻¹) * t ^ (δ / κ)) ≤ _
  simpa only [R, mul_assoc] using hlower

end SWEColored
