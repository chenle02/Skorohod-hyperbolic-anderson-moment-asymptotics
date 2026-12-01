module

public import SWEExactMomentsR6.WaveMomentUpper
import Mathlib.Tactic

@[expose] public section
set_option autoImplicit false

open MeasureTheory Filter SWER6Limits
open scoped ENNReal Topology

namespace SWEColored

variable {α β : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The physical lower bound of Theorem 7.2, with one threshold on t_p
for all admissible real orders and positive times. -/
theorem WaveMomentModel.physicalMoment_uniformLower (M : WaveMomentModel α β Ω P)
    {hα : 0 < α} {hα₁ : α < 1} {hβ : 0 < β} {hβ₁ : β < 1}
    (hLaw : M.RescalingLaw) (hCompare : M.ExtendedMomentComparison)
    (hChaos : M.AttenuatedChaosExpansion hα hα₁ hβ hβ₁)
    (hG : M.IsonormalLaws) (hW : M.WienerIsometry) (hWick : M.WickExpansion hG)
    (hGrowth : DeterministicWaveGrowth) (hRough : RoughMomentBound)
    {θ : ℝ} (hθ : 0 < θ) (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    let hb := M.controlObjective_bddAbove hLaw hCompare hChaos hG hW hWick hGrowth hRough
    let D := variationalConstant α β (unitFeaturePotential_hypA α β) hb
    let κ := 3 - α
    let δ := 4 - α - β
    ∃ T : ℝ, 0 < T ∧ ∀ p t : ℝ, 2 ≤ p → 0 < t → T ≤ orderScaledTime δ p t →
      θ ^ κ⁻¹ * D - ε ≤ (orderScaledTime δ p t) ^ (-(δ / κ)) * Real.log (M.momentNorm θ p t x) := by
  let hb := M.controlObjective_bddAbove hLaw hCompare hChaos hG hW hWick hGrowth hRough
  let D := variationalConstant α β (unitFeaturePotential_hypA α β) hb
  let κ := 3 - α
  let δ := 4 - α - β
  let s := δ / κ
  let C := θ ^ κ⁻¹
  have hκ : 0 < κ := by dsimp [κ]; linarith
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hs : 0 < s := div_pos hδ hκ
  have hC : 0 < C := Real.rpow_pos_of_pos hθ _
  obtain ⟨R₀, hR₀, hlower⟩ := M.attenuatedEndpoint_uniformLower_feature
    hLaw hCompare hChaos hG hW hWick hGrowth hb (div_pos hε hC)
  let T := (R₀ / C) ^ s⁻¹
  have hT : 0 < T := Real.rpow_pos_of_pos (div_pos hR₀ hC) _
  change ∃ T : ℝ, 0 < T ∧ ∀ p t : ℝ, 2 ≤ p → 0 < t → T ≤ orderScaledTime δ p t →
    C * D - ε ≤ (orderScaledTime δ p t) ^ (-s) * Real.log (M.momentNorm θ p t x)
  refine ⟨T, hT, fun p t hp ht htp => ?_⟩
  let τ := orderScaledTime δ p t
  let R := physicalRadius θ κ δ t p
  let U := M.endpoint (attenuatedCovariance α β p) R
  have hτ : 0 < τ := orderScaledTime_pos δ hp ht
  have hscale : R = C * τ ^ s := physicalRadius_orderScaledTime hθ hδ hp ht
  have hR : R₀ ≤ R := by
    have hpower := Real.rpow_le_rpow hT.le htp hs.le
    have hroot : T ^ s = R₀ / C :=
      Real.rpow_inv_rpow (div_nonneg hR₀.le hC.le) hs.ne'
    rw [hroot] at hpower
    rw [hscale, mul_comm C]
    exact (div_le_iff₀ hC).1 hpower
  have hn : M.momentNorm θ p t x = lpNorm U (ENNReal.ofReal p) P :=
    congrArg ENNReal.toReal (M.eLpNorm_rescaling hLaw x hθ hp ht (ENNReal.ofReal p))
  have hl : D - ε / C ≤ Real.log (lpNorm U (ENNReal.ofReal p) P) / R :=
    hlower R hR p hp
  calc
    C * D - ε = C * (D - ε / C) := by rw [mul_sub, mul_div_cancel₀ _ hC.ne']
    _ ≤ C * (Real.log (lpNorm U (ENNReal.ofReal p) P) / R) :=
      mul_le_mul_of_nonneg_left hl hC.le
    _ = τ ^ (-s) * Real.log (M.momentNorm θ p t x) := by
      rw [hn, hscale, Real.rpow_neg hτ.le]
      field_simp [hC.ne', (Real.rpow_pos_of_pos hτ s).ne']

end SWEColored
