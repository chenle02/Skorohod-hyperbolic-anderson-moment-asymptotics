module

public import SWEExactMomentsR6.WaveFullUpper
import Mathlib.Tactic

@[expose] public section
set_option autoImplicit false

open MeasureTheory Filter SWER6Limits
open scoped ENNReal Topology

namespace SWEColored

variable {α β : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The time t_p in (1.8). Its argument δ is the paper's 4−α−β. -/
noncomputable def orderScaledTime (δ p t : ℝ) : ℝ :=
  (p - 1) ^ δ⁻¹ * t

theorem orderScaledTime_pos (δ : ℝ) {p t : ℝ} (hp : 2 ≤ p) (ht : 0 < t) :
    0 < orderScaledTime δ p t :=
  mul_pos (Real.rpow_pos_of_pos (by linarith) _) ht

/-- The physical radius in Lemma 3.1 as a function of t_p. -/
theorem physicalRadius_orderScaledTime {θ κ δ p t : ℝ} (hθ : 0 < θ)
    (hδ : 0 < δ) (hp : 2 ≤ p) (ht : 0 < t) :
    physicalRadius θ κ δ t p = θ ^ κ⁻¹ * orderScaledTime δ p t ^ (δ / κ) := by
  have hp₁ : 0 < p - 1 := by linarith
  unfold orderScaledTime
  rw [physicalRadius_factor θ κ δ t p hθ ht hp,
    Real.mul_rpow (Real.rpow_nonneg hp₁.le _) ht.le,
    ← Real.rpow_mul hp₁.le,
    show δ⁻¹ * (δ / κ) = κ⁻¹ by rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hδ.ne', one_mul]]
  rw [mul_assoc]

/-- The admissible order-time pairs of the paper. -/
def MomentOrderTime := {q : ℝ × ℝ // 2 ≤ q.1 ∧ 0 < q.2}

/-- The joint limit filter t_p → ∞, restricted to the admissible order-time pairs. -/
noncomputable def orderScaledTimeAtTop (δ : ℝ) : Filter MomentOrderTime :=
  comap (fun q => orderScaledTime δ q.val.1 q.val.2) atTop

theorem orderScaledTimeAtTop_neBot (δ : ℝ) : NeBot (orderScaledTimeAtTop δ) := by
  apply comap_neBot_iff_frequently.mpr
  apply (eventually_gt_atTop (0 : ℝ)).frequently.mono
  intro t ht
  refine ⟨⟨(2,t), le_rfl, ht⟩, ?_⟩
  simp only [orderScaledTime, show (2 : ℝ) - 1 = 1 by norm_num, Real.one_rpow, one_mul]

/-- Lê comparison and the order-two rescaling law give the real norm
comparison with the full endpoint at the exact radius of the original order. -/
theorem WaveMomentModel.momentNorm_le_fullEndpoint (M : WaveMomentModel α β Ω P)
    {hα : 0 < α} {hα₁ : α < 1} {hβ : 0 < β} {hβ₁ : β < 1}
    (hLaw : M.RescalingLaw) (hCompare : M.ExtendedMomentComparison)
    (hChaos : M.AttenuatedChaosExpansion hα hα₁ hβ hβ₁)
    {θ p t : ℝ} (x : ℝ) (hθ : 0 < θ) (hp : 2 ≤ p) (ht : 0 < t) :
    M.momentNorm θ p t x ≤ lpNorm
      (M.endpoint (coloredCovariance α β) (physicalRadius θ (3 - α) (4 - α - β) t p)) 2 P := by
  have hrad : physicalRadius ((p - 1) * θ) (3 - α) (4 - α - β) t 2 =
      physicalRadius θ (3 - α) (4 - α - β) t p := by
    unfold physicalRadius
    congr 1
    ring
  have he := M.eLpNorm_le_fullEndpoint_two hLaw hCompare x hθ hp ht
  rw [hrad] at he
  have hR : 0 < physicalRadius θ (3 - α) (4 - α - β) t p := by
    rw [physicalRadius_orderScaledTime hθ (by linarith : 0 < 4 - α - β) hp ht]
    exact mul_pos (Real.rpow_pos_of_pos hθ _) (Real.rpow_pos_of_pos (orderScaledTime_pos _ hp ht) _)
  obtain ⟨hU, _⟩ := M.fullChaosExpansion hChaos hR
  exact ENNReal.toReal_mono hU.eLpNorm_ne_top he

/-- The upper bound of Theorem 6.1 holds after one threshold on t_p,
independent of the admissible real order p. -/
theorem WaveMomentModel.physicalMoment_uniformUpper (M : WaveMomentModel α β Ω P)
    {hα : 0 < α} {hα₁ : α < 1} {hβ : 0 < β} {hβ₁ : β < 1}
    (hLaw : M.RescalingLaw) (hCompare : M.ExtendedMomentComparison)
    (hChaos : M.AttenuatedChaosExpansion hα hα₁ hβ hβ₁)
    (hG : M.IsonormalLaws) (hW : M.WienerIsometry) (hWick : M.WickExpansion hG)
    (hGrowth : DeterministicWaveGrowth) (hRough : RoughMomentBound)
    (hNorms : CutoffFeatureDerivativeNorms) (hsplit : CutoffLogSplit)
    (htail : CutoffTailEstimate) (hfixed : FixedCutoffUpper)
    {θ : ℝ} (hθ : 0 < θ) (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    let hb := M.controlObjective_bddAbove hLaw hCompare hChaos hG hW hWick hGrowth hRough
    let D := variationalConstant α β (unitFeaturePotential_hypA α β) hb
    let κ := 3 - α
    let δ := 4 - α - β
    ∃ T : ℝ, 0 < T ∧ ∀ p t : ℝ, 2 ≤ p → 0 < t → T ≤ orderScaledTime δ p t →
      (orderScaledTime δ p t) ^ (-(δ / κ)) * Real.log (M.momentNorm θ p t x) ≤ θ ^ κ⁻¹ * D + ε := by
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
  have he := M.fullEndpoint_eventualUpper hLaw hCompare hChaos hG hW hWick hGrowth hRough
    hNorms hsplit htail hfixed (div_pos hε hC)
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.1 he
  let R₀ := max r₀ 1
  have hR₀ : 0 < R₀ := zero_lt_one.trans_le (le_max_right _ _)
  let T := (R₀ / C) ^ s⁻¹
  have hT : 0 < T := Real.rpow_pos_of_pos (div_pos hR₀ hC) _
  change ∃ T : ℝ, 0 < T ∧ ∀ p t : ℝ, 2 ≤ p → 0 < t → T ≤ orderScaledTime δ p t →
    orderScaledTime δ p t ^ (-s) * Real.log (M.momentNorm θ p t x) ≤ C * D + ε
  refine ⟨T, hT, fun p t hp ht htp => ?_⟩
  let τ := orderScaledTime δ p t
  let R := physicalRadius θ κ δ t p
  let U := M.endpoint (coloredCovariance α β) R
  have hτ : 0 < τ := orderScaledTime_pos δ hp ht
  have hscale : R = C * τ ^ s := physicalRadius_orderScaledTime hθ hδ hp ht
  have hR : R₀ ≤ R := by
    have hpower := Real.rpow_le_rpow hT.le htp hs.le
    have hroot : T ^ s = R₀ / C := Real.rpow_inv_rpow (div_nonneg hR₀.le hC.le) hs.ne'
    rw [hroot] at hpower
    rw [hscale, mul_comm C]
    exact (div_le_iff₀ hC).1 hpower
  have hu : Real.log (lpNorm U 2 P) / R ≤ D + ε / C :=
    hr₀ R ((le_max_left _ _).trans hR)
  have hlog : Real.log (M.momentNorm θ p t x) ≤ Real.log (lpNorm U 2 P) :=
    Real.log_le_log
      (zero_lt_one.trans_le (M.one_le_physicalMomentNorm hLaw hCompare hChaos hW x hθ hp ht))
      (M.momentNorm_le_fullEndpoint hLaw hCompare hChaos x hθ hp ht)
  calc
    _ ≤ τ ^ (-s) * Real.log (lpNorm U 2 P) :=
        mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg hτ.le _)
    _ = C * (Real.log (lpNorm U 2 P) / R) := by
      rw [hscale, Real.rpow_neg hτ.le]
      field_simp [hC.ne', (Real.rpow_pos_of_pos hτ s).ne']
    _ ≤ C * (D + ε / C) := mul_le_mul_of_nonneg_left hu hC.le
    _ = _ := by rw [mul_add, mul_div_cancel₀ _ hC.ne']

/-- Theorem 6.1 on the paper's joint order-time filter. -/
theorem WaveMomentModel.physicalMomentUpper (M : WaveMomentModel α β Ω P)
    {hα : 0 < α} {hα₁ : α < 1} {hβ : 0 < β} {hβ₁ : β < 1}
    (hLaw : M.RescalingLaw) (hCompare : M.ExtendedMomentComparison)
    (hChaos : M.AttenuatedChaosExpansion hα hα₁ hβ hβ₁)
    (hG : M.IsonormalLaws) (hW : M.WienerIsometry) (hWick : M.WickExpansion hG)
    (hGrowth : DeterministicWaveGrowth) (hRough : RoughMomentBound)
    (hNorms : CutoffFeatureDerivativeNorms) (hsplit : CutoffLogSplit)
    (htail : CutoffTailEstimate) (hfixed : FixedCutoffUpper)
    {θ : ℝ} (hθ : 0 < θ) (x : ℝ) :
    let hb := M.controlObjective_bddAbove hLaw hCompare hChaos hG hW hWick hGrowth hRough
    let D := variationalConstant α β (unitFeaturePotential_hypA α β) hb
    let κ := 3 - α
    let δ := 4 - α - β
    limsup (fun q : MomentOrderTime =>
      orderScaledTime δ q.val.1 q.val.2 ^ (-(δ / κ)) *
        Real.log (M.momentNorm θ q.val.1 q.val.2 x)) (orderScaledTimeAtTop δ) ≤ θ ^ κ⁻¹ * D := by
  let _ := orderScaledTimeAtTop_neBot (4 - α - β)
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨T, _, hT⟩ := M.physicalMoment_uniformUpper hLaw hCompare hChaos hG hW hWick hGrowth
    hRough hNorms hsplit htail hfixed hθ x hε
  apply limsup_le_of_le (isCoboundedUnder_le_of_le _ (x := (0 : ℝ)) fun q =>
    mul_nonneg (Real.rpow_nonneg (orderScaledTime_pos _ q.property.1 q.property.2).le _)
      (Real.log_nonneg (M.one_le_physicalMomentNorm hLaw hCompare hChaos hW x hθ
        q.property.1 q.property.2)))
  rw [orderScaledTimeAtTop, eventually_comap]
  filter_upwards [eventually_ge_atTop T] with t ht q hq
  exact hT q.val.1 q.val.2 q.property.1 q.property.2 (hq ▸ ht)

end SWEColored
