module

public import SWEExactMomentsR6.WaveMomentUpper
import Mathlib.Tactic

@[expose] public section
set_option autoImplicit false

open MeasureTheory Filter
open scoped Topology

namespace SWEColored

variable {α β : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The fractional-time Hurst index for the temporal Riesz exponent β. -/
noncomputable def balanConusHurst (β : ℝ) : ℝ := 1 - β / 2

/-- At this intensity the wave model has Balan–Conus's temporal covariance normalization. -/
noncomputable def balanConusIntensity (β : ℝ) : ℝ :=
  balanConusHurst β * (2 * balanConusHurst β - 1)

theorem balanConusIntensity_pos {β : ℝ} (hβ : β < 1) : 0 < balanConusIntensity β := by
  unfold balanConusIntensity balanConusHurst
  exact mul_pos (by linarith) (by linarith)

/-- The hyperbolic exponent in Balan–Conus agrees with the wave model's exponent. -/
theorem balanConus_timeExponent (α β : ℝ) :
    (2 * balanConusHurst β + 2 - α) / (3 - α) = (4 - α - β) / (3 - α) := by
  unfold balanConusHurst
  congr 1
  ring

/-- Balan–Conus Theorem 7.2, case (ii) in dimension one with initial data
(1,0), specialized to the same physical solution at the matched intensity. -/
def WaveMomentModel.BalanConusSecondMomentLower (M : WaveMomentModel α β Ω P) : Prop :=
  0 < α → α < 1 → 0 < β → β < 1 →
    ∃ c₃ c₄ : ℝ, 0 < c₃ ∧ 0 < c₄ ∧ ∀ t : ℝ, 0 < t → ∀ x : ℝ,
      c₃ * Real.exp (c₄ * t ^ ((2 * balanConusHurst β + 2 - α) / (3 - α))) ≤
        ∫ ω, |M.u (balanConusIntensity β) t x ω| ^ (2 : ℕ) ∂P

/-- The actual variational constant is strictly positive by the
Balan–Conus second-moment lower bound and Theorem 5.1. -/
theorem WaveMomentModel.variationalConstant_pos (M : WaveMomentModel α β Ω P)
    {hα : 0 < α} {hα₁ : α < 1} {hβ : 0 < β} {hβ₁ : β < 1}
    (hLaw : M.RescalingLaw) (hCompare : M.ExtendedMomentComparison)
    (hChaos : M.AttenuatedChaosExpansion hα hα₁ hβ hβ₁)
    (hG : M.IsonormalLaws) (hW : M.WienerIsometry) (hWick : M.WickExpansion hG)
    (hGrowth : DeterministicWaveGrowth) (hRough : RoughMomentBound)
    (hNorms : CutoffFeatureDerivativeNorms) (hsplit : CutoffLogSplit)
    (htail : CutoffTailEstimate) (hfixed : FixedCutoffUpper)
    (hBC : M.BalanConusSecondMomentLower) :
    let hb := M.controlObjective_bddAbove hLaw hCompare hChaos hG hW hWick hGrowth hRough
    0 < variationalConstant α β (unitFeaturePotential_hypA α β) hb := by
  let hb := M.controlObjective_bddAbove hLaw hCompare hChaos hG hW hWick hGrowth hRough
  let D := variationalConstant α β (unitFeaturePotential_hypA α β) hb
  let θ := balanConusIntensity β
  let s := (4 - α - β) / (3 - α)
  let C := θ ^ ((3 - α)⁻¹)
  let a (t : ℝ) := t ^ (-s) * Real.log (M.momentNorm θ 2 t 0)
  have hθ : 0 < θ := balanConusIntensity_pos hβ₁
  have hs : 0 < s := by
    dsimp [s]
    exact div_pos (by linarith) (by linarith)
  have hC : 0 < C := Real.rpow_pos_of_pos hθ _
  obtain ⟨c₃, c₄, hc₃, hc₄, hlow⟩ := hBC hα hα₁ hβ hβ₁
  have hlimLower : Tendsto (fun t : ℝ => (Real.log c₃ / t ^ s + c₄) / 2) atTop (𝓝 (c₄ / 2)) := by
    have htend : Tendsto (fun t : ℝ => Real.log c₃ / t ^ s) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hs)
    simpa only [zero_add] using (htend.add_const c₄).div_const (2 : ℝ)
  have hlower : ∀ᶠ t : ℝ in atTop, (Real.log c₃ / t ^ s + c₄) / 2 ≤ a t := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hPow : 0 < t ^ s := Real.rpow_pos_of_pos ht _
    have hc : c₃ * Real.exp (c₄ * t ^ s) ≤ ∫ ω, |M.u θ t 0 ω| ^ (2 : ℕ) ∂P := by
      simpa only [balanConus_timeExponent, θ, s] using hlow t ht 0
    have hlog := Real.log_le_log (mul_pos hc₃ (Real.exp_pos _)) hc
    rw [Real.log_mul hc₃.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    have hlogRaw := M.log_physicalRawMoment hLaw hCompare hChaos hW 0 hθ le_rfl ht
    simp only [Real.rpow_two] at hlogRaw
    rw [hlogRaw] at hlog
    have hscaled := div_le_div_of_nonneg_right hlog hPow.le
    change (Real.log c₃ / t ^ s + c₄) / 2 ≤ t ^ (-s) * Real.log (M.momentNorm θ 2 t 0)
    rw [Real.rpow_neg ht.le, mul_comm ((t ^ s)⁻¹), ← div_eq_mul_inv]
    have hrew : (Real.log c₃ + c₄ * t ^ s) / t ^ s = Real.log c₃ / t ^ s + c₄ := by
      rw [add_div, mul_div_cancel_right₀ _ hPow.ne']
    rw [hrew] at hscaled
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    exact hscaled.trans_eq (by ring)
  have hlimUpper : limsup a atTop ≤ C * D :=
    (M.secondMomentUpper hLaw hCompare hChaos hG hW hWick hGrowth hRough
      hNorms hsplit htail hfixed).2 θ hθ 0
  obtain ⟨T, _, hT⟩ := M.physicalMoment_uniformUpper hLaw hCompare hChaos hG hW hWick
    hGrowth hRough hNorms hsplit htail hfixed hθ 0 (show (0 : ℝ) < 1 by norm_num)
  have hbounded : IsBoundedUnder (· ≤ ·) atTop a := by
    refine ⟨C * D + 1, ?_⟩
    change ∀ᶠ t : ℝ in atTop, a t ≤ C * D + 1
    filter_upwards [eventually_ge_atTop T, eventually_gt_atTop (0 : ℝ)] with t ht htpos
    have he : orderScaledTime (4 - α - β) 2 t = t := by
      simp only [orderScaledTime, show (2 : ℝ) - 1 = 1 by norm_num, Real.one_rpow, one_mul]
    have h := hT 2 t le_rfl htpos (he.ge.trans' ht)
    simpa only [he, a, s, C, D, hb] using h
  have hlimsupLower : c₄ / 2 ≤ limsup a atTop := by
    refine le_limsup_of_le hbounded (fun b hbound => ?_)
    apply le_of_tendsto hlimLower
    exact hlower.mp (hbound.mono fun _ hu hl => hl.trans hu)
  have hp : 0 < C * D := (half_pos hc₄).trans_le (hlimsupLower.trans hlimUpper)
  exact pos_of_mul_pos_right hp hC.le

end SWEColored
