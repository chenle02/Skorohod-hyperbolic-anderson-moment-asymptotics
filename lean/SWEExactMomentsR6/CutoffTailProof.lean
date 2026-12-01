module

public import SWEExactMomentsR6.RoughPairingAssembly
import Mathlib.Tactic

@[expose] public section
set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace SWEColored

private theorem scaleIntegral_small_le {ρ L : ℝ} (hρ : 0 < ρ) (hL : 0 < L) (v : ℝ) :
    covarianceScaleIntegral (Ioo 0 L) ρ v ≤
      ENNReal.ofReal (L ^ (ρ/2) / Real.Gamma (1+ρ/2)) := by
  unfold covarianceScaleIntegral
  have h₂ : 0 < ρ/2 := by linarith
  have hG : 0 < Real.Gamma (ρ/2) := Real.Gamma_pos_of_pos h₂
  let f (a : ℝ) := a ^ (ρ/2-1) / Real.Gamma (ρ/2)
  have hi : IntegrableOn f (Ioo 0 L) :=
    ((intervalIntegral.integrableOn_Ioo_rpow_iff hL).2 (by linarith : -1 < ρ/2-1)).div_const _
  have hn : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Ioo 0 L)] f :=
    (ae_restrict_mem measurableSet_Ioo).mono fun a ha =>
      div_nonneg (Real.rpow_nonneg ha.1.le _) hG.le
  calc
    _ ≤ ∫⁻ a in Ioo 0 L, ENNReal.ofReal (f a) := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo 0 L) measurableSet_Ioo] with a ha
      apply ENNReal.ofReal_le_ofReal
      unfold covarianceScaleDensity
      have he : Real.exp (-(v ^ 2 * a)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (sq_nonneg v) ha.1.le))
      exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_right (Real.rpow_nonneg ha.1.le _) he) hG.le
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hi hn]
      congr 1
      dsimp [f]
      rw [integral_div, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hL.le,
        integral_rpow (Or.inl (by linarith : -1 < ρ/2-1)), sub_add_cancel,
        Real.zero_rpow h₂.ne', sub_zero, add_comm 1, Real.Gamma_add_one h₂.ne', div_div]

private noncomputable def highScaleConstant (ρ δ : ℝ) : ℝ :=
  Real.Gamma ((ρ+δ)/2) / Real.Gamma (ρ/2)

private theorem highScaleConstant_pos {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) :
    0 < highScaleConstant ρ δ :=
  div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith))

private theorem scaleIntegral_large_le {ρ δ L : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) (hL : 0 < L)
    (v : ℝ) :
    covarianceScaleIntegral (Ioi L) ρ v ≤
      ENNReal.ofReal (highScaleConstant ρ δ * L ^ (-δ/2)) *
        covarianceScaleIntegral (Ioi 0) (ρ+δ) v := by
  let c := highScaleConstant ρ δ * L ^ (-δ/2)
  have hc : 0 ≤ c :=
    mul_nonneg (highScaleConstant_pos hρ hδ).le (Real.rpow_nonneg hL.le _)
  unfold covarianceScaleIntegral
  calc
    _ ≤ ∫⁻ a in Ioi L, ENNReal.ofReal c * ENNReal.ofReal (covarianceScaleDensity (ρ+δ) v a) := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi L) measurableSet_Ioi] with a ha
      rw [← ENNReal.ofReal_mul hc]
      apply ENNReal.ofReal_le_ofReal
      have hap : 0 < a := hL.trans ha
      have hpow : a ^ (ρ/2-1) = a ^ (-δ/2) * a ^ ((ρ+δ)/2-1) := by
        rw [← Real.rpow_add hap]
        congr 1
        ring
      have hG₁ : 0 < Real.Gamma (ρ/2) := Real.Gamma_pos_of_pos (by linarith)
      have hG₂ : 0 < Real.Gamma ((ρ+δ)/2) := Real.Gamma_pos_of_pos (by linarith)
      calc
        _ = (highScaleConstant ρ δ * a ^ (-δ/2)) * covarianceScaleDensity (ρ+δ) v a := by
          unfold covarianceScaleDensity highScaleConstant
          rw [hpow]
          field_simp
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hL ha.le (by linarith))
            (highScaleConstant_pos hρ hδ).le) ?_
          unfold covarianceScaleDensity
          positivity
    _ ≤ _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul' le_rfl (lintegral_mono_set fun _ ha => hL.trans ha)

private noncomputable def scaleTailBound (ρ δ : ℝ) (N : ℕ) (v : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((N : ℝ)^(-ρ/2) / Real.Gamma (1+ρ/2)) +
    ENNReal.ofReal (highScaleConstant ρ δ * (N : ℝ)^(-δ/2)) *
      covarianceScaleIntegral (Ioi 0) (ρ+δ) v

private theorem scaleIntegral_le_cutoff_add_tail {ρ δ : ℝ}
    (hρ : 0 < ρ) (hδ : 0 < δ) {N : ℕ} (hN : 2 ≤ N) (v : ℝ) :
    covarianceScaleIntegral (Ioi 0) ρ v ≤
      covarianceScaleIntegral (Icc (1/(N : ℝ)) N) ρ v + scaleTailBound ρ δ N v := by
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hu : (Ioi (0 : ℝ)) ⊆ Icc (1/(N : ℝ)) N ∪ (Ioo 0 (1/(N : ℝ)) ∪ Ioi (N : ℝ)) := by
    intro a ha
    by_cases h₁ : a < 1/(N : ℝ)
    · exact Or.inr (Or.inl ⟨ha,h₁⟩)
    by_cases h₂ : (N : ℝ) < a
    · exact Or.inr (Or.inr h₂)
    exact Or.inl ⟨le_of_not_gt h₁, le_of_not_gt h₂⟩
  unfold covarianceScaleIntegral
  refine (lintegral_mono_set hu).trans ((lintegral_union_le _ _ _).trans ?_)
  apply add_le_add le_rfl
  refine (lintegral_union_le _ _ _).trans ?_
  unfold scaleTailBound
  apply add_le_add
  · have hs := scaleIntegral_small_le hρ (one_div_pos.mpr hN0) v
    rw [one_div, ← Real.rpow_neg_eq_inv_rpow] at hs
    simpa only [covarianceScaleIntegral, one_div, neg_div] using hs
  · exact scaleIntegral_large_le hρ hδ hN0 v

private noncomputable def lowScaleConstant (ρ : ℝ) : ℝ := (Real.Gamma (1+ρ/2))⁻¹

private theorem lowScaleConstant_pos {ρ : ℝ} (hρ : 0 < ρ) : 0 < lowScaleConstant ρ :=
  inv_pos.mpr (Real.Gamma_pos_of_pos (by linarith))

private noncomputable def scaledRiesz (a b c : ℝ) (z : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal c * roughRieszCovariance a b z

private theorem measurable_scaledRiesz (a b c : ℝ) : Measurable (scaledRiesz a b c) :=
  measurable_const.mul (((measurable_roughRieszFactor b).comp measurable_fst).mul
    ((measurable_roughRieszFactor a).comp measurable_snd))

private theorem covarianceTail_le_four {α β δ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hδ : 0 < δ) {N : ℕ} (hN : 2 ≤ N) (z : ℝ × ℝ) :
    covarianceTail α β N z ≤
      (scaledRiesz α 0 (lowScaleConstant β * (N : ℝ)^(-β/2)) +
        scaledRiesz α (β+δ) (highScaleConstant β δ * (N : ℝ)^(-δ/2)) +
        scaledRiesz 0 β (lowScaleConstant α * (N : ℝ)^(-α/2)) +
        scaledRiesz (α+δ) β (highScaleConstant α δ * (N : ℝ)^(-δ/2))) z := by
  let F (ρ v : ℝ) := covarianceScaleIntegral (Ioi 0) ρ v
  let K (ρ v : ℝ) := covarianceScaleIntegral (Icc (1/(N : ℝ)) N) ρ v
  let B (ρ v : ℝ) := scaleTailBound ρ δ N v
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hK : K β z.1 ≤ F β z.1 :=
    lintegral_mono_set fun _ ha => (one_div_pos.mpr hN0).trans_le ha.1
  have ht := scaleIntegral_le_cutoff_add_tail hβ hδ hN z.1
  have hx := scaleIntegral_le_cutoff_add_tail hα hδ hN z.2
  have ht' : F β z.1 ≤ K β z.1 + B β z.1 := ht
  have hx' : F α z.2 ≤ K α z.2 + B α z.2 := hx
  have hh : F β z.1 * F α z.2 ≤
      K β z.1 * K α z.2 + (B β z.1 * F α z.2 + F β z.1 * B α z.2) := by
    calc
      _ ≤ (K β z.1 + B β z.1) * F α z.2 := mul_le_mul' ht' le_rfl
      _ = K β z.1 * F α z.2 + B β z.1 * F α z.2 := by rw [add_mul]
      _ ≤ K β z.1 * (K α z.2 + B α z.2) + B β z.1 * F α z.2 :=
        add_le_add (mul_le_mul' le_rfl hx') le_rfl
      _ = K β z.1 * K α z.2 + (B β z.1 * F α z.2 + K β z.1 * B α z.2) := by
        rw [mul_add]
        ac_rfl
      _ ≤ _ := add_le_add le_rfl (add_le_add le_rfl (mul_le_mul' hK le_rfl))
  change F β z.1 * F α z.2 - K β z.1 * K α z.2 ≤ _
  have htail : F β z.1 * F α z.2 - K β z.1 * K α z.2 ≤
      B β z.1 * F α z.2 + F β z.1 * B α z.2 :=
    tsub_le_iff_right.mpr (by simpa only [add_comm (K β z.1 * K α z.2)] using hh)
  refine htail.trans_eq ?_
  simp only [B, scaleTailBound, F, Pi.add_apply, scaledRiesz, roughRieszCovariance, roughRieszFactor,
    ite_eq_right hα.ne', ite_eq_right hβ.ne',
    ite_eq_right (add_pos hα hδ).ne', ite_eq_right (add_pos hβ hδ).ne']
  have hl (ρ : ℝ) :
      (N : ℝ)^(-ρ/2) / Real.Gamma (1+ρ/2) =
        lowScaleConstant ρ * (N : ℝ)^(-ρ/2) := by
    unfold lowScaleConstant
    rw [div_eq_mul_inv, mul_comm]
  simp only [hl, mul_add, add_mul]
  ac_rfl

private noncomputable def tailRateConstant (a b d : ℝ) : ℝ :=
  2 * (d * roughMomentConstant a b)^((3-a)⁻¹)

private theorem tailRateConstant_pos {a b d : ℝ} (ha : a ∈ Ico (0 : ℝ) 1)
    (hb : b ∈ Ico (0 : ℝ) 1) (hd : 0 < d) : 0 < tailRateConstant a b d :=
  mul_pos two_pos (Real.rpow_pos_of_pos (mul_pos hd (roughMomentConstant_pos ha hb)) _)

private theorem pairingMomentSeries_powerScale_le {a b d y R : ℝ}
    (ha : a ∈ Ico (0 : ℝ) 1) (hb : b ∈ Ico (0 : ℝ) 1)
    (hd : 0 < d) (hy : 0 < y) (hR : 0 < R) :
    pairingMomentSeries R (scaledRiesz a b (d*y)) ≤
      ENNReal.ofReal (2 * Real.exp 1 *
        Real.exp (tailRateConstant a b d * y^((3-a)⁻¹) * R)) := by
  have hc := mul_pos hd hy
  refine (pairingMomentSeries_le_momentGammaSeries ha hb hc hR).trans ?_
  have h := momentGammaSeries_le_exp ha (roughMomentConstant_pos ha hb) hc hR
  refine h.trans_eq ?_
  congr 2
  unfold tailRateConstant
  rw [mul_right_comm d y, Real.mul_rpow (by have := roughMomentConstant_pos ha hb; positivity) hy.le]
  ring_nf

/-- The four-term quantitative cutoff-tail estimate (5.14). -/
theorem cutoffTailEstimate : CutoffTailEstimate := by
  intro α β δ hα hβ hδ hδlim
  have haI : α ∈ Ico (0 : ℝ) 1 := ⟨hα.1.le, hα.2⟩
  have hbI : β ∈ Ico (0 : ℝ) 1 := ⟨hβ.1.le, hβ.2⟩
  have ha₀ : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
  have haδ : α+δ ∈ Ico (0 : ℝ) 1 :=
    ⟨(add_pos hα.1 hδ).le, by linarith [hδlim.trans_le (min_le_left _ _)]⟩
  have hbδ : β+δ ∈ Ico (0 : ℝ) 1 :=
    ⟨(add_pos hβ.1 hδ).le, by linarith [hδlim.trans_le (min_le_right _ _)]⟩
  let d₁ := lowScaleConstant β
  let d₂ := highScaleConstant β δ
  let d₃ := lowScaleConstant α
  let d₄ := highScaleConstant α δ
  have hd₁ : 0 < d₁ := lowScaleConstant_pos hβ.1
  have hd₂ : 0 < d₂ := highScaleConstant_pos hβ.1 hδ
  have hd₃ : 0 < d₃ := lowScaleConstant_pos hα.1
  have hd₄ : 0 < d₄ := highScaleConstant_pos hα.1 hδ
  let k₁ := tailRateConstant α 0 d₁
  let k₂ := tailRateConstant α (β+δ) d₂
  let k₃ := tailRateConstant 0 β d₃
  let k₄ := tailRateConstant (α+δ) β d₄
  have hk₁ : 0 < k₁ := tailRateConstant_pos haI ha₀ hd₁
  have hk₂ : 0 < k₂ := tailRateConstant_pos haI hbδ hd₂
  have hk₃ : 0 < k₃ := tailRateConstant_pos ha₀ hbI hd₃
  have hk₄ : 0 < k₄ := tailRateConstant_pos haδ hbI hd₄
  let B := 2 * Real.exp 1
  let K := k₁ + k₂ + k₃ + k₄
  have hB : 0 < B := by dsimp [B]; positivity
  have hK : 0 < K := add_pos (add_pos (add_pos hk₁ hk₂) hk₃) hk₄
  refine ⟨B^4, K, pow_pos hB _, hK, ?_⟩
  intro N hN R hR
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  let p (r : ℝ) := (N : ℝ)^(-r/2)
  have hp (r : ℝ) : 0 < p r := Real.rpow_pos_of_pos hN0 _
  let e₁ := (p β)^((3-α)⁻¹)
  let e₂ := (p δ)^((3-α)⁻¹)
  let e₃ := (p α)^((3-(0 : ℝ))⁻¹)
  let e₄ := (p δ)^((3-(α+δ))⁻¹)
  let Q₁ := scaledRiesz α 0 (d₁ * p β)
  let Q₂ := scaledRiesz α (β+δ) (d₂ * p δ)
  let Q₃ := scaledRiesz 0 β (d₃ * p α)
  let Q₄ := scaledRiesz (α+δ) β (d₄ * p δ)
  have hQ₁ : Measurable Q₁ := measurable_scaledRiesz _ _ _
  have hQ₂ : Measurable Q₂ := measurable_scaledRiesz _ _ _
  have hQ₃ : Measurable Q₃ := measurable_scaledRiesz _ _ _
  have hQ₄ : Measurable Q₄ := measurable_scaledRiesz _ _ _
  have hdom : ∀ z, covarianceTail α β N z ≤ (Q₁+Q₂+Q₃+Q₄) z :=
    covarianceTail_le_four hα.1 hβ.1 hδ hN
  have hsplit : pairingMomentSeries R (Q₁+Q₂+Q₃+Q₄) ≤
      pairingMomentSeries R Q₁ * pairingMomentSeries R Q₂ *
        pairingMomentSeries R Q₃ * pairingMomentSeries R Q₄ := by
    have hh₁ := pairingMomentSeries_add_le_mul hR hQ₁ hQ₂
    have hh₂ := pairingMomentSeries_add_le_mul hR (hQ₁.add hQ₂) hQ₃
    have hh₃ := pairingMomentSeries_add_le_mul hR ((hQ₁.add hQ₂).add hQ₃) hQ₄
    exact hh₃.trans (mul_le_mul' (hh₂.trans (mul_le_mul' hh₁ le_rfl)) le_rfl)
  have hscale {a b d y : ℝ} (ha : a ∈ Ico (0 : ℝ) 1) (hb : b ∈ Ico (0 : ℝ) 1)
      (hd : 0 < d) (hy : 0 < y) (hk : tailRateConstant a b d ≤ K) :
      pairingMomentSeries R (scaledRiesz a b (d*y)) ≤
        ENNReal.ofReal (B * Real.exp (K * y^((3-a)⁻¹) * R)) := by
    refine (pairingMomentSeries_powerScale_le ha hb hd hy hR).trans ?_
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB.le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk (Real.rpow_nonneg hy.le _)) hR.le
  have h₁ : pairingMomentSeries R Q₁ ≤ ENNReal.ofReal (B * Real.exp (K*e₁*R)) :=
    hscale haI ha₀ hd₁ (hp β) (by change k₁ ≤ K; dsimp only [K]; linarith)
  have h₂ : pairingMomentSeries R Q₂ ≤ ENNReal.ofReal (B * Real.exp (K*e₂*R)) :=
    hscale haI hbδ hd₂ (hp δ) (by change k₂ ≤ K; dsimp only [K]; linarith)
  have h₃ : pairingMomentSeries R Q₃ ≤ ENNReal.ofReal (B * Real.exp (K*e₃*R)) :=
    hscale ha₀ hbI hd₃ (hp α) (by change k₃ ≤ K; dsimp only [K]; linarith)
  have h₄ : pairingMomentSeries R Q₄ ≤ ENNReal.ofReal (B * Real.exp (K*e₄*R)) :=
    hscale haδ hbI hd₄ (hp δ) (by change k₄ ≤ K; dsimp only [K]; linarith)
  have he : e₁+e₂+e₃+e₄ = cutoffTailError α β δ N := by
    unfold cutoffTailError
    dsimp only [e₁,e₂,e₃,e₄,p]
    rw [sub_zero, show 3-(α+δ) = 3-α-δ by ring]
    simp only [one_div]
  have hbound : pairingMomentSeries R (covarianceTail α β N) ≤
      ENNReal.ofReal (B^4 * Real.exp (K * cutoffTailError α β δ N * R)) := by
    calc
      _ ≤ _ := pairingMomentSeries_mono R hdom
      _ ≤ _ := hsplit
      _ ≤ ENNReal.ofReal (B * Real.exp (K*e₁*R)) * ENNReal.ofReal (B * Real.exp (K*e₂*R)) *
          ENNReal.ofReal (B * Real.exp (K*e₃*R)) * ENNReal.ofReal (B * Real.exp (K*e₄*R)) :=
        mul_le_mul' (mul_le_mul' (mul_le_mul' h₁ h₂) h₃) h₄
      _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [← he, show K*(e₁+e₂+e₃+e₄)*R = K*e₁*R + K*e₂*R + K*e₃*R + K*e₄*R by ring]
        simp only [Real.exp_add]
        ring
  have hfin : pairingMomentSeries R (covarianceTail α β N) ≠ ∞ :=
    (hbound.trans_lt ENNReal.ofReal_lt_top).ne
  have hpos : 0 < (pairingMomentSeries R (covarianceTail α β N)).toReal := by
    have h := ENNReal.toReal_mono hfin (one_le_pairingMomentSeries R (covarianceTail α β N))
    exact zero_lt_one.trans_le (by simpa only [ENNReal.toReal_one] using h)
  have hm := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  rw [ENNReal.toReal_ofReal (by positivity)] at hm
  have hl := Real.log_le_log hpos hm
  rw [Real.log_mul (pow_ne_zero _ hB.ne') (Real.exp_ne_zero _), Real.log_exp] at hl
  apply (div_le_iff₀ hR).mpr
  exact hl.trans_eq (by field_simp)

end SWEColored
