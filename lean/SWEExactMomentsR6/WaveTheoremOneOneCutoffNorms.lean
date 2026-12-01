module

public import SWEExactMomentsR6.CutoffDerivativeNorms
public import SWEExactMomentsR6.WaveTheoremOneOne

@[expose] public section
set_option autoImplicit false

open MeasureTheory Filter
open scoped Topology

namespace SWEColored

variable {α β : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Theorem 1.1 with the cutoff Gaussian derivative norms supplied by Lemma 5.3. -/
theorem WaveMomentModel.theoremOneOne' (M : WaveMomentModel α β Ω P)
    (hα : 0 < α) (hα₁ : α < 1) (hβ : 0 < β) (hβ₁ : β < 1)
    (hLaw : M.RescalingLaw) (hCompare : M.ExtendedMomentComparison)
    (hChaos : M.AttenuatedChaosExpansion hα hα₁ hβ hβ₁)
    (hG : M.IsonormalLaws) (hW : M.WienerIsometry) (hWick : M.WickExpansion hG)
    (hGrowth : DeterministicWaveGrowth) (hRough : RoughMomentBound)
    (hsplit : CutoffLogSplit)
    (htail : CutoffTailEstimate) (hfixed : FixedCutoffUpper)
    (hBC : M.BalanConusSecondMomentLower) :
    let hb := M.controlObjective_bddAbove hLaw hCompare hChaos hG hW hWick hGrowth hRough
    let D := variationalConstant α β (unitFeaturePotential_hypA α β) hb
    let κ := 3 - α
    let δ := 4 - α - β
    let s := δ / κ
    0 < D ∧ BddAbove (Set.range fun f => controlObjective α β f (unitFeaturePotential_hypA α β f)) ∧
      ∀ (θ : ℝ), 0 < θ → ∀ (x : ℝ),
        (∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 < T ∧
          ∀ p t : ℝ, 2 ≤ p → 0 < t → T ≤ orderScaledTime δ p t →
            |orderScaledTime δ p t ^ (-s) * Real.log (M.momentNorm θ p t x) - θ ^ κ⁻¹ * D| < ε) ∧
        Tendsto (fun q : MomentOrderTime => orderScaledTime δ q.val.1 q.val.2 ^ (-s) *
          Real.log (M.momentNorm θ q.val.1 q.val.2 x)) (orderScaledTimeAtTop δ) (𝓝 (θ ^ κ⁻¹ * D)) ∧
        (∀ t : ℝ, 0 < t →
          Tendsto (fun p : ℝ => p ^ (-(1 + κ⁻¹)) *
            Real.log (∫ ω, |M.u θ t x ω| ^ p ∂P)) atTop (𝓝 (θ ^ κ⁻¹ * t ^ s * D))) ∧
        (∀ p : ℝ, 2 ≤ p →
          Tendsto (fun t : ℝ => t ^ (-s) *
            Real.log (∫ ω, |M.u θ t x ω| ^ p ∂P)) atTop (𝓝 (p * (p - 1) ^ κ⁻¹ * θ ^ κ⁻¹ * D))) :=
  M.theoremOneOne hα hα₁ hβ hβ₁ hLaw hCompare hChaos hG hW hWick hGrowth hRough
    cutoffFeatureDerivativeNorms hsplit htail hfixed hBC

end SWEColored
