module

public import SWEExactMomentsR6.WaveMomentLower
public import SWEExactMomentsR6.WaveMomentPositivity
import Mathlib.Tactic

@[expose] public section
set_option autoImplicit false

open MeasureTheory Filter SWER6Limits
open scoped Topology

namespace SWEColored

variable {α β : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private theorem orderScaledTime_power {κ δ p t : ℝ} (hδ : 0 < δ)
    (hp : 2 ≤ p) (ht : 0 < t) :
    orderScaledTime δ p t ^ (δ / κ) = (p - 1) ^ κ⁻¹ * t ^ (δ / κ) := by
  calc
    _ = physicalRadius 1 κ δ t p := by
      simpa only [Real.one_rpow, one_mul] using
        (physicalRadius_orderScaledTime (θ := 1) (κ := κ) zero_lt_one hδ hp ht).symm
    _ = _ := by
      simpa only [Real.one_rpow, one_mul] using physicalRadius_factor 1 κ δ t p zero_lt_one ht hp

private def fixedTimePair (t : ℝ) (ht : 0 < t) (p : ℝ) : MomentOrderTime :=
  ⟨(max 2 p, t), le_max_left _ _, ht⟩

private def fixedOrderPair (p : ℝ) (hp : 2 ≤ p) (t : ℝ) : MomentOrderTime :=
  ⟨(p, max 1 t), hp, zero_lt_one.trans_le (le_max_left _ _)⟩

private theorem fixedTimePair_tendsto {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t) :
    Tendsto (fixedTimePair t ht) atTop (orderScaledTimeAtTop δ) := by
  have hbase : Tendsto (fun p : ℝ => p - 1) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (b + 1)] with p hp
    linarith
  have hs : Tendsto (fun p : ℝ => orderScaledTime δ p t) atTop atTop := by
    have h := (tendsto_rpow_atTop (inv_pos.mpr hδ)).comp hbase
    simpa only [Function.comp_apply, mul_comm, orderScaledTime] using h.const_mul_atTop ht
  rw [orderScaledTimeAtTop, tendsto_comap_iff]
  apply hs.congr'
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with p hp
  simp only [Function.comp_apply, fixedTimePair, max_eq_right hp]

private theorem fixedOrderPair_tendsto (δ : ℝ) {p : ℝ} (hp : 2 ≤ p) :
    Tendsto (fixedOrderPair p hp) atTop (orderScaledTimeAtTop δ) := by
  have hc : 0 < (p - 1) ^ δ⁻¹ := Real.rpow_pos_of_pos (by linarith) _
  have hs : Tendsto (fun t : ℝ => orderScaledTime δ p t) atTop atTop :=
    tendsto_id.const_mul_atTop hc
  rw [orderScaledTimeAtTop, tendsto_comap_iff]
  apply hs.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  simp only [Function.comp_apply, fixedOrderPair, max_eq_right ht]

private theorem orderRatio_rpow_tendsto (r : ℝ) :
    Tendsto (fun p : ℝ => ((p - 1) / p) ^ r) atTop (𝓝 1) := by
  have h : Tendsto (fun p : ℝ => 1 - p⁻¹) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_atTop_zero
  have hs : Tendsto (fun p : ℝ => (p - 1) / p) atTop (𝓝 1) := by
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
    field_simp [hp.ne']
  simpa only [Real.one_rpow] using hs.rpow_const (Or.inl one_ne_zero)

private theorem fixedTime_rawMoment_limit (M : WaveMomentModel α β Ω P)
    {hα : 0 < α} {hα₁ : α < 1} {hβ : 0 < β} {hβ₁ : β < 1}
    (hLaw : M.RescalingLaw) (hCompare : M.ExtendedMomentComparison)
    (hChaos : M.AttenuatedChaosExpansion hα hα₁ hβ hβ₁) (hW : M.WienerIsometry)
    {θ L t : ℝ} (hθ : 0 < θ) (x : ℝ) (ht : 0 < t)
    (hJoint : Tendsto (fun q : MomentOrderTime =>
      orderScaledTime (4 - α - β) q.val.1 q.val.2 ^ (-((4 - α - β) / (3 - α))) *
        Real.log (M.momentNorm θ q.val.1 q.val.2 x))
      (orderScaledTimeAtTop (4 - α - β)) (𝓝 L)) :
    Tendsto (fun p : ℝ => p ^ (-(1 + (3 - α)⁻¹)) *
      Real.log (∫ ω, |M.u θ t x ω| ^ p ∂P)) atTop (𝓝 (t ^ ((4 - α - β) / (3 - α)) * L)) := by
  let κ := 3 - α
  let δ := 4 - α - β
  let s := δ / κ
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hcomp := hJoint.comp (fixedTimePair_tendsto (δ := δ) hδ ht)
  have hj : Tendsto (fun p : ℝ => orderScaledTime δ p t ^ (-s) *
      Real.log (M.momentNorm θ p t x)) atTop (𝓝 L) := by
    apply hcomp.congr'
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with p hp
    simp only [Function.comp_apply, fixedTimePair, max_eq_right hp, s, δ, κ]
  have hfactor : Tendsto (fun p : ℝ => ((p - 1) / p) ^ κ⁻¹ * t ^ s) atTop (𝓝 (t ^ s)) := by
    simpa only [one_mul] using (orderRatio_rpow_tendsto κ⁻¹).mul_const (t ^ s)
  apply (hfactor.mul hj).congr'
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with p hp
  let τ := orderScaledTime δ p t
  have hτ : 0 < τ := orderScaledTime_pos δ hp ht
  have hp' : 0 < p := zero_lt_two.trans_le hp
  have hp₁ : 0 ≤ p - 1 := by linarith
  have hscale : τ ^ s = (p - 1) ^ κ⁻¹ * t ^ s := orderScaledTime_power hδ hp ht
  have hpow : p ^ (-(1 + κ⁻¹)) * p = p ^ (-κ⁻¹) := by
    rw [show p ^ (-(1 + κ⁻¹)) * p = p ^ (-(1 + κ⁻¹)) * p ^ (1 : ℝ) by rw [Real.rpow_one],
      ← Real.rpow_add hp']
    congr 1
    ring
  have hcoeff : ((p - 1) / p) ^ κ⁻¹ * t ^ s = (p ^ (-(1 + κ⁻¹)) * p) * τ ^ s := by
    rw [hscale, hpow, Real.div_rpow hp₁ hp'.le, Real.rpow_neg hp'.le]
    ring
  change ((p - 1) / p) ^ κ⁻¹ * t ^ s * (τ ^ (-s) * Real.log (M.momentNorm θ p t x)) =
    p ^ (-(1 + κ⁻¹)) * Real.log (∫ ω, |M.u θ t x ω| ^ p ∂P)
  rw [hcoeff, M.log_physicalRawMoment hLaw hCompare hChaos hW x hθ hp ht, Real.rpow_neg hτ.le]
  field_simp [(Real.rpow_pos_of_pos hτ s).ne']

private theorem fixedOrder_rawMoment_limit (M : WaveMomentModel α β Ω P)
    {hα : 0 < α} {hα₁ : α < 1} {hβ : 0 < β} {hβ₁ : β < 1}
    (hLaw : M.RescalingLaw) (hCompare : M.ExtendedMomentComparison)
    (hChaos : M.AttenuatedChaosExpansion hα hα₁ hβ hβ₁) (hW : M.WienerIsometry)
    {θ L p : ℝ} (hθ : 0 < θ) (x : ℝ) (hp : 2 ≤ p)
    (hJoint : Tendsto (fun q : MomentOrderTime =>
      orderScaledTime (4 - α - β) q.val.1 q.val.2 ^ (-((4 - α - β) / (3 - α))) *
        Real.log (M.momentNorm θ q.val.1 q.val.2 x))
      (orderScaledTimeAtTop (4 - α - β)) (𝓝 L)) :
    Tendsto (fun t : ℝ => t ^ (-((4 - α - β) / (3 - α))) *
      Real.log (∫ ω, |M.u θ t x ω| ^ p ∂P)) atTop (𝓝 (p * (p - 1) ^ (3 - α)⁻¹ * L)) := by
  let κ := 3 - α
  let δ := 4 - α - β
  let s := δ / κ
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hcomp := hJoint.comp (fixedOrderPair_tendsto δ hp)
  have hj : Tendsto (fun t : ℝ => orderScaledTime δ p t ^ (-s) *
      Real.log (M.momentNorm θ p t x)) atTop (𝓝 L) := by
    apply hcomp.congr'
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    simp only [Function.comp_apply, fixedOrderPair, max_eq_right ht, s, δ, κ]
  apply (hj.const_mul (p * (p - 1) ^ κ⁻¹)).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  let τ := orderScaledTime δ p t
  have hτ : 0 < τ := orderScaledTime_pos δ hp ht
  have htPow : 0 < t ^ s := Real.rpow_pos_of_pos ht _
  have hp₁ : 0 < p - 1 := by linarith
  have hscale : τ ^ s = (p - 1) ^ κ⁻¹ * t ^ s := orderScaledTime_power hδ hp ht
  change (p * (p - 1) ^ κ⁻¹) * (τ ^ (-s) * Real.log (M.momentNorm θ p t x)) =
    t ^ (-s) * Real.log (∫ ω, |M.u θ t x ω| ^ p ∂P)
  rw [M.log_physicalRawMoment hLaw hCompare hChaos hW x hθ hp ht, Real.rpow_neg hτ.le,
    Real.rpow_neg ht.le, hscale]
  field_simp [(Real.rpow_pos_of_pos hp₁ κ⁻¹).ne', htPow.ne']

/-- Theorem 1.1 of arXiv:2611.37647v1, conditional on the named
inputs. The same concrete variational constant appears in all three limits.
The two fixed-variable limits use the literal physical moment integrals. -/
theorem WaveMomentModel.theoremOneOne (M : WaveMomentModel α β Ω P)
    (hα : 0 < α) (hα₁ : α < 1) (hβ : 0 < β) (hβ₁ : β < 1)
    (hLaw : M.RescalingLaw) (hCompare : M.ExtendedMomentComparison)
    (hChaos : M.AttenuatedChaosExpansion hα hα₁ hβ hβ₁)
    (hG : M.IsonormalLaws) (hW : M.WienerIsometry) (hWick : M.WickExpansion hG)
    (hGrowth : DeterministicWaveGrowth) (hRough : RoughMomentBound)
    (hNorms : CutoffFeatureDerivativeNorms) (hsplit : CutoffLogSplit)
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
            Real.log (∫ ω, |M.u θ t x ω| ^ p ∂P)) atTop (𝓝 (p * (p - 1) ^ κ⁻¹ * θ ^ κ⁻¹ * D))) := by
  let hb := M.controlObjective_bddAbove hLaw hCompare hChaos hG hW hWick hGrowth hRough
  let D := variationalConstant α β (unitFeaturePotential_hypA α β) hb
  let κ := 3 - α
  let δ := 4 - α - β
  let s := δ / κ
  have hD : 0 < D := M.variationalConstant_pos hLaw hCompare hChaos hG hW hWick hGrowth hRough
    hNorms hsplit htail hfixed hBC
  refine ⟨hD, hb, fun θ hθ x => ?_⟩
  let L := θ ^ κ⁻¹ * D
  have hthreshold : ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 < T ∧
      ∀ p t : ℝ, 2 ≤ p → 0 < t → T ≤ orderScaledTime δ p t →
        |orderScaledTime δ p t ^ (-s) * Real.log (M.momentNorm θ p t x) - L| < ε := by
    intro ε hε
    have hh : 0 < ε / 2 := half_pos hε
    obtain ⟨U, hU, hu⟩ := M.physicalMoment_uniformUpper hLaw hCompare hChaos hG hW hWick hGrowth hRough
      hNorms hsplit htail hfixed hθ x hh
    obtain ⟨T, hT, hl⟩ := M.physicalMoment_uniformLower hLaw hCompare hChaos hG hW hWick hGrowth hRough
      hθ x hh
    refine ⟨max T U, hT.trans_le (le_max_left _ _), fun p t hp ht h => ?_⟩
    have hup := hu p t hp ht ((le_max_right _ _).trans h)
    have hlo := hl p t hp ht ((le_max_left _ _).trans h)
    change orderScaledTime δ p t ^ (-s) * Real.log (M.momentNorm θ p t x) ≤ L + ε / 2 at hup
    change L - ε / 2 ≤ orderScaledTime δ p t ^ (-s) * Real.log (M.momentNorm θ p t x) at hlo
    rw [abs_lt]
    constructor <;> linarith
  have hJoint : Tendsto (fun q : MomentOrderTime => orderScaledTime δ q.val.1 q.val.2 ^ (-s) *
      Real.log (M.momentNorm θ q.val.1 q.val.2 x)) (orderScaledTimeAtTop δ) (𝓝 L) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨T, _, hT⟩ := hthreshold ε hε
    simp_rw [Real.dist_eq]
    rw [orderScaledTimeAtTop, eventually_comap]
    filter_upwards [eventually_ge_atTop T] with t ht q hq
    exact hT q.val.1 q.val.2 q.property.1 q.property.2 (hq ▸ ht)
  refine ⟨hthreshold, hJoint, ?_, ?_⟩
  · intro t ht
    have h := fixedTime_rawMoment_limit M hLaw hCompare hChaos hW hθ x ht hJoint
    have he : t ^ s * L = θ ^ κ⁻¹ * t ^ s * D := by unfold L; ring
    rw [he] at h
    exact h
  · intro p hp
    have h := fixedOrder_rawMoment_limit M hLaw hCompare hChaos hW hθ x hp hJoint
    simpa only [L, κ, mul_assoc] using h

end SWEColored
