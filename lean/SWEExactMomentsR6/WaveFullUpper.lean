module

public import SWEExactMomentsR6.CutoffObjectiveComparison
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic

@[expose] public section
set_option autoImplicit false

open MeasureTheory Filter Set SWER6Limits
open scoped ENNReal Topology

namespace SWEColored

variable {α β : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Comparing to one fixed cutoff removes its tail from the full second
log rate. The cutoff objective range is bounded before applying Theorem 5.2. -/
theorem pairingMomentSeries_full_eventualUpper {α β : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (hβ : β ∈ Ioo (0 : ℝ) 1)
    (hNorms : CutoffFeatureDerivativeNorms) (hRough : RoughMomentBound)
    (hsplit : CutoffLogSplit) (htail : CutoffTailEstimate) (hfixed : FixedCutoffUpper)
    (hglobal : BddAbove (Set.range fun f =>
      controlObjective α β f (unitFeaturePotential_hypA α β f)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop,
      Real.log (pairingMomentSeries R (coloredCovariance α β)).toReal / (2 * R) ≤
        variationalConstant α β (unitFeaturePotential_hypA α β) hglobal + ε := by
  have hh : 0 < ε / 2 := half_pos hε
  obtain ⟨N, hN, R₁, hR₁, ht⟩ := pairingMomentSeries_full_le_cutoff_eventually hα hβ hsplit htail hh
  have hb := cutoffControlObjective_range_bddAbove hα hβ hNorms hglobal hN
  have hD := cutoffVariationalConstant_le_global hα hβ hNorms hglobal hN
  obtain ⟨R₂, _, hcut⟩ := hfixed α β hα hβ N hN hb (ε / 2) hh
  filter_upwards [eventually_ge_atTop R₁, eventually_ge_atTop R₂] with R hr₁ hr₂
  have hR : 0 < R := hR₁.trans_le hr₁
  have _hfinite := cutoff_pairingMomentSeries_finite hα hβ hRough hN hR
  have htransfer := ht N le_rfl R hr₁
  have hupper := hcut R hr₂
  linarith

/-- The eventual full-endpoint upper bound, with the actual global range
bound derived from the named premises. -/
theorem WaveMomentModel.fullEndpoint_eventualUpper (M : WaveMomentModel α β Ω P)
    {hα : 0 < α} {hα₁ : α < 1} {hβ : 0 < β} {hβ₁ : β < 1}
    (hLaw : M.RescalingLaw) (hCompare : M.ExtendedMomentComparison)
    (hChaos : M.AttenuatedChaosExpansion hα hα₁ hβ hβ₁)
    (hG : M.IsonormalLaws) (hW : M.WienerIsometry) (hWick : M.WickExpansion hG)
    (hGrowth : DeterministicWaveGrowth) (hRough : RoughMomentBound)
    (hNorms : CutoffFeatureDerivativeNorms) (hsplit : CutoffLogSplit)
    (htail : CutoffTailEstimate) (hfixed : FixedCutoffUpper)
    {ε : ℝ} (hε : 0 < ε) :
    let hb := M.controlObjective_bddAbove hLaw hCompare hChaos hG hW hWick hGrowth hRough
    ∀ᶠ R : ℝ in atTop,
      Real.log (lpNorm (M.endpoint (coloredCovariance α β) R) 2 P) / R ≤
        variationalConstant α β (unitFeaturePotential_hypA α β) hb + ε := by
  let hb := M.controlObjective_bddAbove hLaw hCompare hChaos hG hW hWick hGrowth hRough
  have hm := pairingMomentSeries_full_eventualUpper ⟨hα, hα₁⟩ ⟨hβ, hβ₁⟩
    hNorms hRough hsplit htail hfixed hb hε
  dsimp only
  filter_upwards [eventually_gt_atTop (0 : ℝ), hm] with R hR h
  obtain ⟨_, hEq⟩ := M.fullEndpoint_logRate_two hChaos hW hR
  exact hEq.le.trans h

private theorem limsup_le_of_tolerance {f : ℝ → ℝ} {D : ℝ}
    (hnonneg : ∀ᶠ R : ℝ in atTop, 0 ≤ f R)
    (hupper : ∀ ε > 0, ∀ᶠ R : ℝ in atTop, f R ≤ D + ε) :
    limsup f atTop ≤ D :=
  le_of_forall_pos_le_add fun ε hε =>
    limsup_le_of_le (isCoboundedUnder_le_of_eventually_le atTop hnonneg) (hupper ε hε)

/-- Theorem 5.1, including the physical second-moment consequence of the
order-two equality in law. -/
theorem WaveMomentModel.secondMomentUpper (M : WaveMomentModel α β Ω P)
    {hα : 0 < α} {hα₁ : α < 1} {hβ : 0 < β} {hβ₁ : β < 1}
    (hLaw : M.RescalingLaw) (hCompare : M.ExtendedMomentComparison)
    (hChaos : M.AttenuatedChaosExpansion hα hα₁ hβ hβ₁)
    (hG : M.IsonormalLaws) (hW : M.WienerIsometry) (hWick : M.WickExpansion hG)
    (hGrowth : DeterministicWaveGrowth) (hRough : RoughMomentBound)
    (hNorms : CutoffFeatureDerivativeNorms) (hsplit : CutoffLogSplit)
    (htail : CutoffTailEstimate) (hfixed : FixedCutoffUpper) :
    let hb := M.controlObjective_bddAbove hLaw hCompare hChaos hG hW hWick hGrowth hRough
    let D := variationalConstant α β (unitFeaturePotential_hypA α β) hb
    limsup (fun R : ℝ => Real.log (lpNorm (M.endpoint (coloredCovariance α β) R) 2 P) / R) atTop ≤ D ∧
      ∀ θ : ℝ, 0 < θ → ∀ x : ℝ,
        limsup (fun t : ℝ => t ^ (-((4 - α - β) / (3 - α))) * Real.log (M.momentNorm θ 2 t x)) atTop ≤
          θ ^ ((3 - α)⁻¹) * D := by
  let hb := M.controlObjective_bddAbove hLaw hCompare hChaos hG hW hWick hGrowth hRough
  let D := variationalConstant α β (unitFeaturePotential_hypA α β) hb
  let a (R : ℝ) := Real.log (lpNorm (M.endpoint (coloredCovariance α β) R) 2 P) / R
  change limsup a atTop ≤ D ∧ _
  have hu (ε : ℝ) (hε : 0 < ε) : ∀ᶠ R : ℝ in atTop, a R ≤ D + ε :=
    M.fullEndpoint_eventualUpper hLaw hCompare hChaos hG hW hWick hGrowth hRough hNorms hsplit htail hfixed hε
  constructor
  · apply limsup_le_of_tolerance _ hu
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    obtain ⟨hfin, he⟩ := M.fullEndpoint_logRate_two hChaos hW hR
    change 0 ≤ Real.log (lpNorm (M.endpoint (coloredCovariance α β) R) 2 P) / R
    rw [he]
    have h1 : 1 ≤ (pairingMomentSeries R (coloredCovariance α β)).toReal := by
      simpa only [ENNReal.toReal_one] using
        ENNReal.toReal_mono hfin.ne (one_le_pairingMomentSeries R (coloredCovariance α β))
    exact div_nonneg (Real.log_nonneg h1) (by positivity)
  · intro θ hθ x
    let κ := 3 - α
    let δ := 4 - α - β
    let s := δ / κ
    let C := θ ^ κ⁻¹
    let r (t : ℝ) := physicalRadius θ κ δ t 2
    let g (t : ℝ) := t ^ (-s) * Real.log (M.momentNorm θ 2 t x)
    have hκ : 0 < κ := by dsimp [κ]; linarith
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hs : 0 < s := div_pos hδ hκ
    have hC : 0 < C := Real.rpow_pos_of_pos hθ _
    have hscale (t : ℝ) (ht : 0 < t) : r t = C * t ^ s := by
      simpa only [r, C, s, show (2 : ℝ) - 1 = 1 by norm_num, Real.one_rpow, mul_one] using
        physicalRadius_factor θ κ δ t 2 hθ ht le_rfl
    have hrad : Tendsto r atTop atTop :=
      ((tendsto_rpow_atTop hs).const_mul_atTop hC).congr'
        ((eventually_gt_atTop (0 : ℝ)).mono fun t ht => (hscale t ht).symm)
    have hRate (t : ℝ) (ht : 0 < t) : g t = C * a (r t) := by
      have he := M.eLpNorm_rescaling hLaw (p := 2) x hθ le_rfl ht 2
      have hn : M.momentNorm θ 2 t x = lpNorm (M.endpoint (coloredCovariance α β) (r t)) 2 P := by
        simpa only [WaveMomentModel.momentNorm, ENNReal.ofReal_ofNat, ← toReal_eLpNorm,
          r, κ, δ, attenuatedCovariance_two] using congrArg ENNReal.toReal he
      unfold g a
      rw [hn, hscale t ht, Real.rpow_neg ht.le]
      have hpow : t ^ s ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
      field_simp [hC.ne', hpow]
    change limsup g atTop ≤ C * D
    apply limsup_le_of_tolerance
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      exact mul_nonneg (Real.rpow_nonneg ht.le _)
        (Real.log_nonneg (M.one_le_physicalMomentNorm hLaw hCompare hChaos hW x hθ le_rfl ht))
    · intro ε hε
      have h := hrad.eventually (hu (ε / C) (div_pos hε hC))
      filter_upwards [eventually_gt_atTop (0 : ℝ), h] with t ht ht'
      rw [hRate t ht]
      refine (mul_le_mul_of_nonneg_left ht' hC.le).trans_eq ?_
      rw [mul_add, mul_div_cancel₀ _ hC.ne']

end SWEColored
