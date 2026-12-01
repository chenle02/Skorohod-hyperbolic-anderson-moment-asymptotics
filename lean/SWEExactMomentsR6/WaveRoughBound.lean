module

public import SWEExactMomentsR6.FeaturePotentialRegularity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

@[expose] public section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace SWEColored

variable {α β : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The Riesz factor in Lemma 5.15, with the zero exponent represented by
the constant one. For positive exponents the Gaussian mixture supplies the
extended value at the singularity. -/
noncomputable def roughRieszFactor (a x : ℝ) : ℝ≥0∞ :=
  if a = 0 then 1 else covarianceScaleIntegral (Ioi 0) a x

theorem roughRieszFactor_eq_rpow {a x : ℝ} (ha : 0 ≤ a) (hx : x ≠ 0) :
    roughRieszFactor a x = ENNReal.ofReal (|x| ^ (-a)) := by
  rcases ha.eq_or_lt with h | h
  · subst a
    simp [roughRieszFactor]
  · rw [roughRieszFactor, ite_eq_right h.ne', covarianceScaleIntegral_eq_riesz h hx]

/-- The positive Riesz exponent has infinite covariance at zero displacement. -/
theorem roughRieszFactor_zero_eq_top {a : ℝ} (ha : 0 < a) :
    roughRieszFactor a 0 = ∞ := by
  rw [roughRieszFactor, ite_eq_right ha.ne']
  by_contra h
  have hg : 0 < Real.Gamma (a / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hd (v : ℝ) : covarianceScaleDensity a 0 v = v ^ (a / 2 - 1) / Real.Gamma (a / 2) := by
    simp [covarianceScaleDensity]
  have hm : ContinuousOn (covarianceScaleDensity a 0) (Ioi 0) := by
    rw [show covarianceScaleDensity a 0 = _ from funext hd]
    exact (continuousOn_id.rpow_const fun _ hv => Or.inl hv.ne').div_const _
  have hn : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Ioi 0)] covarianceScaleDensity a 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    rw [hd]
    exact div_nonneg (Real.rpow_nonneg hv.le _) hg.le
  have hi : IntegrableOn (covarianceScaleDensity a 0) (Ioi 0) :=
    ⟨hm.aestronglyMeasurable measurableSet_Ioi,
      (hasFiniteIntegral_iff_ofReal hn).2 (lt_top_iff_ne_top.mpr h)⟩
  apply not_integrableOn_Ioi_rpow (a / 2 - 1)
  refine (hi.mul_const (Real.Gamma (a / 2))).congr (Eventually.of_forall fun v => ?_)
  exact (congrArg (· * Real.Gamma (a / 2)) (hd v)).trans (div_mul_cancel₀ _ hg.ne')

/-- The covariance Q_{a,b} in the rough moment estimate. -/
noncomputable def roughRieszCovariance (a b : ℝ) (z : ℝ × ℝ) : ℝ≥0∞ :=
  roughRieszFactor b z.1 * roughRieszFactor a z.2

theorem roughRieszCovariance_eq_colored {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    roughRieszCovariance a b = coloredCovariance a b := by
  funext z
  simp only [roughRieszCovariance, roughRieszFactor, coloredCovariance, ite_eq_right ha.ne', ite_eq_right hb.ne']

/-- The nonnegative Gamma series in (5.11), beginning at degree zero. -/
noncomputable def momentGammaSeries (a A c R : ℝ) : ℝ≥0∞ :=
  ∑' n : ℕ, ENNReal.ofReal (((c * A * R ^ (3 - a)) ^ n) /
    Real.Gamma ((3 - a) * (n : ℝ) + 1))

/-- Lemma 5.15, including the two inequalities of (5.11) with their stated
parameter dependence. The majorant of the nonnegative series is finite. -/
def RoughMomentBound : Prop :=
  ∃ (A : ℝ → ℝ → ℝ) (c₁ c₂ : ℝ → ℝ),
    (∀ a ∈ Ico (0 : ℝ) 1, 0 < c₁ a ∧ 0 < c₂ a) ∧
    ∀ a ∈ Ico (0 : ℝ) 1, ∀ b ∈ Ico (0 : ℝ) 1,
      0 < A a b ∧ ∀ c R : ℝ, 0 < c → 0 < R →
        pairingMomentSeries R (fun z => ENNReal.ofReal c * roughRieszCovariance a b z) ≤
          momentGammaSeries a (A a b) c R ∧
        momentGammaSeries a (A a b) c R ≤
          ENNReal.ofReal (c₁ a * Real.exp (c₂ a * (c * A a b) ^ ((3 - a)⁻¹) * R))

/-- The finite extended Gamma majorant from (5.11) is a genuine
summable series of real terms. -/
theorem momentGammaSeries_summable_of_lt_top {a A c R : ℝ} (ha : a < 1)
    (hA : 0 < A) (hc : 0 < c) (hR : 0 < R) (hfin : momentGammaSeries a A c R < ∞) :
    Summable (fun n : ℕ => ((c * A * R ^ (3 - a)) ^ n) /
      Real.Gamma ((3 - a) * (n : ℝ) + 1)) := by
  unfold momentGammaSeries at hfin
  have hnonneg (n : ℕ) : 0 ≤ ((c * A * R ^ (3 - a)) ^ n) /
      Real.Gamma ((3 - a) * (n : ℝ) + 1) := by
    have ha₃ : 0 < 3 - a := by linarith
    have hγ : 0 < Real.Gamma ((3 - a) * (n : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
    positivity
  simpa only [ENNReal.toReal_ofReal (hnonneg _)] using ENNReal.summable_toReal hfin.ne

/-- The full covariance has the rough exponential bound at c = 1. -/
theorem pairingMomentSeries_full_rough {α β : ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (hβ : 0 < β) (hβ₁ : β < 1)
    (hRough : RoughMomentBound) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧
      ∀ R : ℝ, 0 < R →
        pairingMomentSeries R (coloredCovariance α β) ≤ ENNReal.ofReal (C * Real.exp (K * R)) := by
  obtain ⟨A, c₁, c₂, hc, h⟩ := hRough
  have ha : α ∈ Ico (0 : ℝ) 1 := ⟨hα.le, hα₁⟩
  have hb : β ∈ Ico (0 : ℝ) 1 := ⟨hβ.le, hβ₁⟩
  obtain ⟨hA, h⟩ := h α ha β hb
  obtain ⟨hc₁, hc₂⟩ := hc α ha
  refine ⟨c₁ α, c₂ α * (A α β) ^ ((3 - α)⁻¹), hc₁,
    mul_pos hc₂ (Real.rpow_pos_of_pos hA _), fun R hR => ?_⟩
  obtain ⟨hle, hupper⟩ := h 1 R zero_lt_one hR
  simpa only [ENNReal.ofReal_one, one_mul, roughRieszCovariance_eq_colored hα hβ] using
    hle.trans hupper

/-- At order two the normalized full log norm is the log of the actual
pairing series divided by 2R. The series is finite from its L² identification. -/
theorem WaveMomentModel.fullEndpoint_logRate_two (M : WaveMomentModel α β Ω P)
    {hα : 0 < α} {hα₁ : α < 1} {hβ : 0 < β} {hβ₁ : β < 1}
    (hChaos : M.AttenuatedChaosExpansion hα hα₁ hβ hβ₁) (hW : M.WienerIsometry)
    {R : ℝ} (hR : 0 < R) :
    let S := pairingMomentSeries R (coloredCovariance α β)
    S < ∞ ∧
      Real.log (lpNorm (M.endpoint (coloredCovariance α β) R) 2 P) / R =
        Real.log S.toReal / (2 * R) := by
  let S := pairingMomentSeries R (coloredCovariance α β)
  let U := M.endpoint (coloredCovariance α β) R
  obtain ⟨hU, _⟩ := M.fullChaosExpansion hChaos hR
  have he := M.fullSecondMoment_eq_pairingMomentSeries hChaos hW hR
  have hi : Integrable (fun ω => |U ω| ^ 2) P := by simpa only [sq_abs] using hU.integrable_sq
  have hn : 0 ≤ᵐ[P] fun ω => |U ω| ^ 2 := Eventually.of_forall fun _ => sq_nonneg _
  have hS : ENNReal.ofReal (∫ ω, |U ω| ^ 2 ∂P) = S :=
    (ofReal_integral_eq_lintegral_ofReal hi hn).trans he
  have hfin : S < ∞ := by rw [← hS]; exact ENNReal.ofReal_lt_top
  have hInt : (∫ ω, |U ω| ^ 2 ∂P) = S.toReal := by
    rw [← hS, ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]
  have hpos : 0 < S.toReal := zero_lt_one.trans_le (by
    simpa using ENNReal.toReal_mono hfin.ne (one_le_pairingMomentSeries R (coloredCovariance α β)))
  have hnorm : lpNorm U 2 P = S.toReal ^ (2 : ℝ)⁻¹ := by
    have hmeas : AEStronglyMeasurable U P := hU.aestronglyMeasurable
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hmeas]
    simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, hInt]
  refine ⟨hfin, ?_⟩
  change Real.log (lpNorm U 2 P) / R = _
  rw [hnorm, Real.log_rpow hpos]
  ring

/-- The actual global control objective is bounded above by a constant
independent of the control. This is the finiteness argument for D in the
proof of Theorem 7.2. -/
theorem WaveMomentModel.controlObjective_bddAbove (M : WaveMomentModel α β Ω P)
    {hα : 0 < α} {hα₁ : α < 1} {hβ : 0 < β} {hβ₁ : β < 1}
    (hLaw : M.RescalingLaw) (hCompare : M.ExtendedMomentComparison)
    (hChaos : M.AttenuatedChaosExpansion hα hα₁ hβ hβ₁)
    (hG : M.IsonormalLaws) (hW : M.WienerIsometry) (hWick : M.WickExpansion hG)
    (hGrowth : DeterministicWaveGrowth) (hRough : RoughMomentBound) :
    BddAbove (Set.range fun f => controlObjective α β f (unitFeaturePotential_hypA α β f)) := by
  obtain ⟨C, K, hC, _, hbound⟩ := pairingMomentSeries_full_rough hα hα₁ hβ hβ₁ hRough
  let J (f : PositiveControl) := controlObjective α β f (unitFeaturePotential_hypA α β f)
  let l (R : ℝ) (f : PositiveControl) :=
    Real.log (deterministicWaveEndpoint R (unitFeaturePotential α β f) ⟨1, by simp⟩ 0) / R -
      ‖controlToLp α β f‖ ^ 2 / 2
  let m (R : ℝ) := Real.log (lpNorm (M.endpoint (coloredCovariance α β) R) 2 P) / R
  let B := (max (Real.log C) 0 + K) / 2
  have hlim (f : PositiveControl) : Tendsto (fun R => l R f) atTop (𝓝 (J f)) :=
    controlRate_tendsto_objective hGrowth f (unitFeaturePotential_hypA α β f)
  have hcomp (f : PositiveControl) : ∀ᶠ R in atTop, l R f ≤ m R := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    simpa only [l, m, attenuatedCovariance_two, ENNReal.ofReal_ofNat] using
      M.attenuatedEndpoint_logControlLower hLaw hCompare hChaos hG hW hWick hR le_rfl f
  have hrough : ∀ᶠ R in atTop, m R ≤ B := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR₁
    have hR : 0 < R := zero_lt_one.trans_le hR₁
    obtain ⟨hfin, hm⟩ := M.fullEndpoint_logRate_two hChaos hW hR
    have hpos : 0 < (pairingMomentSeries R (coloredCovariance α β)).toReal :=
      zero_lt_one.trans_le (by
        simpa using (ENNReal.toReal_mono hfin.ne
          (one_le_pairingMomentSeries R (coloredCovariance α β))))
    have hCexp : 0 < C * Real.exp (K * R) := mul_pos hC (Real.exp_pos _)
    have hb : (pairingMomentSeries R (coloredCovariance α β)).toReal ≤ C * Real.exp (K * R) := by
      simpa only [ENNReal.toReal_ofReal hCexp.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top (hbound R hR)
    have hl := Real.log_le_log hpos hb
    rw [Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp] at hl
    have hL : Real.log C ≤ max (Real.log C) 0 * R :=
      (le_max_left _ _).trans (le_mul_of_one_le_right (le_max_right _ _) hR₁)
    change Real.log (lpNorm (M.endpoint (coloredCovariance α β) R) 2 P) / R ≤ B
    rw [hm]
    apply (div_le_iff₀ (by positivity : 0 < 2 * R)).2
    exact hl.trans (by dsimp [B]; linarith [hL])
  have hJ := SWER6Limits.objective_le_of_rates J l m B hlim hcomp hrough
  refine ⟨B, ?_⟩
  rintro _ ⟨f, rfl⟩
  exact hJ f

end SWEColored
