module

public import SWEExactMomentsR6.WaveSecondMoment
import Mathlib.Tactic

@[expose] public section
set_option autoImplicit false

open MeasureTheory SWER6Limits
open scoped ENNReal

namespace SWEColored

variable {α β : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private theorem radius_pos {θ κ δ t p : ℝ} (hθ : 0 < θ) (ht : 0 < t) (hp : 2 ≤ p) :
    0 < physicalRadius θ κ δ t p := by
  have hp' : 0 < p - 1 := by linarith
  exact Real.rpow_pos_of_pos (mul_pos hθ (mul_pos hp' (Real.rpow_pos_of_pos ht _))) _

/-- Lê's comparison followed by the order-two rescaling law, in extended norms. -/
theorem WaveMomentModel.eLpNorm_le_fullEndpoint_two (M : WaveMomentModel α β Ω P)
    (hLaw : M.RescalingLaw) (hCompare : M.ExtendedMomentComparison)
    {θ p t : ℝ} (x : ℝ) (hθ : 0 < θ) (hp : 2 ≤ p) (ht : 0 < t) :
    eLpNorm (M.u θ t x) (ENNReal.ofReal p) P ≤
      eLpNorm (M.endpoint (coloredCovariance α β)
        (physicalRadius ((p - 1) * θ) (3 - α) (4 - α - β) t 2)) 2 P := by
  have hθ' : 0 < (p - 1) * θ := mul_pos (by linarith) hθ
  calc
    _ ≤ eLpNorm (M.u ((p - 1) * θ) t x) 2 P := hCompare θ p t x hθ hp ht
    _ = _ := by
      simpa only [attenuatedCovariance_two] using M.eLpNorm_rescaling hLaw
        (p := 2) x hθ' le_rfl ht 2

/-- Finite physical moments follow before converting the comparison to real norms. -/
theorem WaveMomentModel.physicalMoment_memLp (M : WaveMomentModel α β Ω P)
    {hα : 0 < α} {hα₁ : α < 1} {hβ : 0 < β} {hβ₁ : β < 1}
    (hLaw : M.RescalingLaw) (hCompare : M.ExtendedMomentComparison)
    (hChaos : M.AttenuatedChaosExpansion hα hα₁ hβ hβ₁)
    {θ p t : ℝ} (x : ℝ) (hθ : 0 < θ) (hp : 2 ≤ p) (ht : 0 < t) :
    MemLp (M.u θ t x) (ENNReal.ofReal p) P := by
  have hθ' : 0 < (p - 1) * θ := mul_pos (by linarith) hθ
  obtain ⟨hU, _⟩ := M.fullChaosExpansion hChaos (radius_pos hθ' ht le_rfl :
    0 < physicalRadius ((p - 1) * θ) (3 - α) (4 - α - β) t 2)
  exact (M.eLpNorm_le_fullEndpoint_two hLaw hCompare x hθ hp ht).trans_lt hU.eLpNorm_lt_top

/-- Every positive rescaled radius is represented by the unit-time
physical parameters, so equality of laws transfers finite membership to it. -/
theorem WaveMomentModel.attenuatedEndpoint_memLp (M : WaveMomentModel α β Ω P)
    {hα : 0 < α} {hα₁ : α < 1} {hβ : 0 < β} {hβ₁ : β < 1}
    (hLaw : M.RescalingLaw) (hCompare : M.ExtendedMomentComparison)
    (hChaos : M.AttenuatedChaosExpansion hα hα₁ hβ hβ₁)
    {R p : ℝ} (hR : 0 < R) (hp : 2 ≤ p) :
    MemLp (M.endpoint (attenuatedCovariance α β p) R) (ENNReal.ofReal p) P := by
  let θ := R ^ (3 - α) / (p - 1)
  have hp' : 0 < p - 1 := by linarith
  have hθ : 0 < θ := div_pos (Real.rpow_pos_of_pos hR _) hp'
  have hκ : (3 - α : ℝ) ≠ 0 := by linarith
  have hrad : physicalRadius θ (3 - α) (4 - α - β) 1 p = R := by
    unfold physicalRadius θ
    rw [Real.one_rpow, mul_one, div_mul_cancel₀ _ hp'.ne', Real.rpow_rpow_inv hR.le hκ]
  have he := M.eLpNorm_rescaling hLaw (p := p) (t := 1) 0 hθ hp zero_lt_one (ENNReal.ofReal p)
  rw [hrad] at he
  rw [memLp_iff, ← he]
  exact (M.physicalMoment_memLp hLaw hCompare hChaos 0 hθ hp zero_lt_one).eLpNorm_lt_top

private theorem integral_abs_rpow_eq_lpNorm_rpow {f : Ω → ℝ} {p : ℝ}
    (hp : 0 < p) (hf : MemLp f (ENNReal.ofReal p) P) :
    (∫ ω, |f ω| ^ p ∂P) = lpNorm f (ENNReal.ofReal p) P ^ p := by
  have hnonneg : 0 ≤ ∫ ω, |f ω| ^ p ∂P :=
    integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
  rw [lpNorm_eq_integral_norm_rpow_toReal (by simp [hp]) (by simp) hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le]
  simpa only [Real.norm_eq_abs] using (Real.rpow_inv_rpow hnonneg hp.ne').symm

/-- The literal physical moment is integrable and equals the p-th power of m. -/
theorem WaveMomentModel.physicalRawMoment (M : WaveMomentModel α β Ω P)
    {hα : 0 < α} {hα₁ : α < 1} {hβ : 0 < β} {hβ₁ : β < 1}
    (hLaw : M.RescalingLaw) (hCompare : M.ExtendedMomentComparison)
    (hChaos : M.AttenuatedChaosExpansion hα hα₁ hβ hβ₁)
    {θ p t : ℝ} (x : ℝ) (hθ : 0 < θ) (hp : 2 ≤ p) (ht : 0 < t) :
    Integrable (fun ω => |M.u θ t x ω| ^ p) P ∧
      (∫ ω, |M.u θ t x ω| ^ p ∂P) = M.momentNorm θ p t x ^ p := by
  have hp' : 0 < p := by linarith
  have hf := M.physicalMoment_memLp hLaw hCompare hChaos x hθ hp ht
  have hi := (integrable_norm_rpow_iff hf.aestronglyMeasurable
    (p := ENNReal.ofReal p) (by simp [hp']) (by simp)).2 hf
  exact ⟨by simpa only [ENNReal.toReal_ofReal hp'.le, Real.norm_eq_abs] using hi,
    integral_abs_rpow_eq_lpNorm_rpow hp' hf⟩

/-- Degree zero and the square series give the lower bound one for the
physical norm at every real order at least two. -/
theorem WaveMomentModel.one_le_physicalMomentNorm (M : WaveMomentModel α β Ω P)
    {hα : 0 < α} {hα₁ : α < 1} {hβ : 0 < β} {hβ₁ : β < 1}
    (hLaw : M.RescalingLaw) (hCompare : M.ExtendedMomentComparison)
    (hChaos : M.AttenuatedChaosExpansion hα hα₁ hβ hβ₁) (hW : M.WienerIsometry)
    {θ p t : ℝ} (x : ℝ) (hθ : 0 < θ) (hp : 2 ≤ p) (ht : 0 < t) :
    1 ≤ M.momentNorm θ p t x := by
  let _ := M.probability
  let R := physicalRadius θ (3 - α) (4 - α - β) t 2
  let U := M.endpoint (coloredCovariance α β) R
  have hR : 0 < R := radius_pos hθ ht le_rfl
  obtain ⟨hU, _⟩ := M.fullChaosExpansion hChaos hR
  have hs := M.fullSecondMoment hChaos hW hR
  have hInt : 1 ≤ ∫ ω, |U ω| ^ 2 ∂P := by
    apply le_of_sub_nonneg
    change 0 ≤ (∫ ω, |M.endpoint (coloredCovariance α β) R ω| ^ 2 ∂P) - 1
    rw [← hs.tsum_eq]
    exact tsum_nonneg fun _ => by positivity
  have hsq : (∫ ω, |U ω| ^ 2 ∂P) = lpNorm U 2 P ^ (2 : ℕ) := by
    have hU' : MemLp U (ENNReal.ofReal 2) P := by simpa using hU
    simpa only [ENNReal.ofReal_ofNat, Real.rpow_two] using
      integral_abs_rpow_eq_lpNorm_rpow (by norm_num : (0 : ℝ) < 2) hU'
  have hfull : 1 ≤ lpNorm U 2 P := by
    rw [hsq] at hInt
    by_contra! hlt
    have hn : (lpNorm U 2 P) ^ (2 : ℕ) < 1 :=
      (sq_lt_one_iff_abs_lt_one (lpNorm U 2 P)).2 (by rwa [abs_of_nonneg lpNorm_nonneg])
    exact hn.not_ge hInt
  have he : eLpNorm (M.u θ t x) 2 P = eLpNorm U 2 P := by
    simpa only [U, R, attenuatedCovariance_two] using
      M.eLpNorm_rescaling hLaw (p := 2) x hθ le_rfl ht 2
  have hp' : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal hp
  have hf := M.physicalMoment_memLp hLaw hCompare hChaos x hθ hp ht
  have hmono : lpNorm (M.u θ t x) 2 P ≤ M.momentNorm θ p t x :=
    ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le hp')
  exact hfull.trans ((congrArg ENNReal.toReal he).ge.trans hmono)

/-- The logarithm of the physical raw moment uses the exact real-order factor. -/
theorem WaveMomentModel.log_physicalRawMoment (M : WaveMomentModel α β Ω P)
    {hα : 0 < α} {hα₁ : α < 1} {hβ : 0 < β} {hβ₁ : β < 1}
    (hLaw : M.RescalingLaw) (hCompare : M.ExtendedMomentComparison)
    (hChaos : M.AttenuatedChaosExpansion hα hα₁ hβ hβ₁) (hW : M.WienerIsometry)
    {θ p t : ℝ} (x : ℝ) (hθ : 0 < θ) (hp : 2 ≤ p) (ht : 0 < t) :
    Real.log (∫ ω, |M.u θ t x ω| ^ p ∂P) = p * Real.log (M.momentNorm θ p t x) := by
  rw [(M.physicalRawMoment hLaw hCompare hChaos x hθ hp ht).2,
    Real.log_rpow (zero_lt_one.trans_le (M.one_le_physicalMomentNorm hLaw hCompare hChaos hW x hθ hp ht))]

end SWEColored
