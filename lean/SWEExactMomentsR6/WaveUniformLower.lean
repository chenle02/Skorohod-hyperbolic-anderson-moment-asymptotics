module

public import SWEExactMomentsR6.WaveControlPairing
import Mathlib.Tactic

@[expose] public section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace SWEColored

variable {α β : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Theorem 4.7 of the colored-noise paper, with C∞ spatial sections.
The deterministic note’s Theorem 1.1(i) uses C¹ spatial sections. -/
def DeterministicWaveGrowth : Prop :=
  ∀ (V : UnitTime → ℝ → ℝ), PotentialHypA V →
    Tendsto (fun R : ℝ => Real.log (deterministicWaveEndpoint R V ⟨1, by simp⟩ 0) / R)
      atTop (𝓝 (spatialPhi V))

/-- Subtracting the fixed control cost from Theorem 4.7 gives the
control objective J in (1.12). -/
theorem controlRate_tendsto_objective (hGrowth : DeterministicWaveGrowth)
    (f : PositiveControl) (hA : PotentialHypA (unitFeaturePotential α β f)) :
    Tendsto (fun R : ℝ =>
      Real.log (deterministicWaveEndpoint R (unitFeaturePotential α β f) ⟨1, by simp⟩ 0) / R -
        ‖controlToLp α β f‖ ^ 2 / 2) atTop (𝓝 (controlObjective α β f hA)) :=
  (hGrowth (unitFeaturePotential α β f) hA).sub_const _

/-- One threshold for a fixed control makes the normalized rescaled log
norm at least J(f) minus the tolerance for every real p ≥ 2. -/
theorem WaveMomentModel.attenuatedEndpoint_eventually_controlObjectiveLower
    (M : WaveMomentModel α β Ω P)
    {hα : 0 < α} {hα₁ : α < 1} {hβ : 0 < β} {hβ₁ : β < 1}
    (hLaw : M.RescalingLaw) (hCompare : M.ExtendedMomentComparison)
    (hChaos : M.AttenuatedChaosExpansion hα hα₁ hβ hβ₁)
    (hG : M.IsonormalLaws) (hW : M.WienerIsometry) (hWick : M.WickExpansion hG)
    (hGrowth : DeterministicWaveGrowth)
    (f : PositiveControl) (hA : PotentialHypA (unitFeaturePotential α β f))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R → ∀ p : ℝ, 2 ≤ p →
      controlObjective α β f hA - ε ≤
        Real.log (lpNorm (M.endpoint (attenuatedCovariance α β p) R) (ENNReal.ofReal p) P) / R := by
  have ht := controlRate_tendsto_objective hGrowth f hA
  have he := ht.eventually (eventually_gt_nhds (sub_lt_self _ hε))
  obtain ⟨r, hr⟩ := eventually_atTop.1 he
  refine ⟨max r 1, lt_of_lt_of_le zero_lt_one (le_max_right r 1), ?_⟩
  intro R hR p hp
  have hRpos : 0 < R := zero_lt_one.trans_le ((le_max_right r 1).trans hR)
  exact (hr R ((le_max_left r 1).trans hR)).le.trans
    (M.attenuatedEndpoint_logControlLower hLaw hCompare hChaos hG hW hWick hRpos hp f)

/-- The uniform lower half of Theorem 7.2. The near-maximizing original
control and its threshold are selected before the real order. -/
theorem WaveMomentModel.attenuatedEndpoint_uniformLower (M : WaveMomentModel α β Ω P)
    {hα : 0 < α} {hα₁ : α < 1} {hβ : 0 < β} {hβ₁ : β < 1}
    (hLaw : M.RescalingLaw) (hCompare : M.ExtendedMomentComparison)
    (hChaos : M.AttenuatedChaosExpansion hα hα₁ hβ hβ₁)
    (hG : M.IsonormalLaws) (hW : M.WienerIsometry) (hWick : M.WickExpansion hG)
    (hGrowth : DeterministicWaveGrowth)
    (hA : ∀ f : PositiveControl, PotentialHypA (unitFeaturePotential α β f))
    (hbounded : BddAbove (Set.range fun f => controlObjective α β f (hA f)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R → ∀ p : ℝ, 2 ≤ p →
      variationalConstant α β hA hbounded - ε ≤
        Real.log (lpNorm (M.endpoint (attenuatedCovariance α β p) R) (ENNReal.ofReal p) P) / R := by
  let D := variationalConstant α β hA hbounded
  have hhalf : 0 < ε / 2 := half_pos hε
  have hnear : D - ε / 2 < sSup (Set.range fun f => controlObjective α β f (hA f)) :=
    sub_lt_self D hhalf
  obtain ⟨_, ⟨f, rfl⟩, hf⟩ :=
    (lt_csSup_iff hbounded (controlObjective_range_nonempty α β hA)).1 hnear
  obtain ⟨R₀, hR₀, hcontrol⟩ :=
    M.attenuatedEndpoint_eventually_controlObjectiveLower hLaw hCompare hChaos hG hW hWick
      hGrowth f (hA f) hhalf
  refine ⟨R₀, hR₀, ?_⟩
  intro R hR p hp
  exact le_trans (show D - ε ≤ controlObjective α β f (hA f) - ε / 2 by linarith [hf])
    (hcontrol R hR p hp)

end SWEColored
