module
public import SWEExactMomentsR5.RadiusApplication
public import SWEExactMomentsR5.RadiusDefinition

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter
open scoped ENNReal
namespace SWER5

/-- Compose the actual feature radius with a random potential, derive finite attained
controls almost everywhere, and apply only the controlwise observable comparison. -/
theorem feature_radius_controlwise {Ω H B : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B]
    (μ : Measure Ω) (T : H →L[ℝ] B) (hT : IsCompactOperator T)
    (Y : Ω → B) (hY : Measurable Y) (W : Ω → ℂ)
    {eps R eta D accuracy : ℝ} (heps : 0 ≤ eps) (hR : 0 < R)
    (htail : ∀ a : ℝ, 0 ≤ a → μ {ω | ENNReal.ofReal a < SWEExtendedRadius.radius T eps (Y ω)} ≤
      ENNReal.ofReal (Real.exp (-R*a^2)))
    (hcontrol : ∀ᵐ ω ∂μ, ∀ f : H, ‖Y ω - T f‖ ≤ eps →
      ‖W ω‖^2 ≤ Real.exp (2*R*(D+accuracy)) * Real.exp ((1-eta)*R*‖f‖^2)) :
    Measurable (fun ω => SWEExtendedRadius.radius T eps (Y ω)) ∧
    (∀ᵐ ω ∂μ, SWEExtendedRadius.radius T eps (Y ω) < ∞) ∧
    (∀ᵐ ω ∂μ, ∃ f : H, ‖Y ω - T f‖ ≤ eps ∧
      ‖f‖ = (SWEExtendedRadius.radius T eps (Y ω)).toReal) ∧
    (∀ᵐ ω ∂μ, ‖W ω‖^2 ≤ Real.exp (2*R*(D+accuracy)) *
      Real.exp ((1-eta)*R*((SWEExtendedRadius.radius T eps (Y ω)).toReal)^2)) := by
  have hm := (SWEExtendedRadius.radius_measurable T hT eps heps).comp hY
  have hf := extended_radius_ae_finite μ (fun ω => SWEExtendedRadius.radius T eps (Y ω)) hR htail
  have hmin : ∀ᵐ ω ∂μ, ∃ f : H, ‖Y ω - T f‖ ≤ eps ∧
      ‖f‖ = (SWEExtendedRadius.radius T eps (Y ω)).toReal := by
    filter_upwards [hf] with ω hω
    have hne : ∃ f : H, ‖Y ω - T f‖ ≤ eps := by
      by_contra hn
      have he := SWEExtendedRadius.radius_empty T eps (Y ω) hn
      rw [he] at hω
      exact lt_irrefl _ hω
    obtain ⟨f, hfeas, he⟩ := SWEExtendedRadius.radius_minimum T eps (Y ω) hne
    refine ⟨f, hfeas, ?_⟩
    rw [he, ENNReal.toReal_ofReal (norm_nonneg f)]
  refine ⟨hm, hf, hmin, ?_⟩
  filter_upwards [hmin, hcontrol] with ω hω hc
  obtain ⟨f, hfeas, he⟩ := hω
  have hb := hc f hfeas
  rwa [he] at hb

/-- Actual feature-map/random-potential/complex-observable expectation consumer.
No radial bound, minimizer, radius measurability or integrability is supplied. -/
theorem feature_radius_observable_bound {Ω H B : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (T : H →L[ℝ] B) (hT : IsCompactOperator T)
    (Y : Ω → B) (hY : Measurable Y) (W : Ω → ℂ) (hW : Measurable W)
    {eps R eta D accuracy : ℝ} (heps : 0 ≤ eps) (hR : 0 < R)
    (heta : 0 < eta) (heta1 : eta ≤ 1)
    (htail : ∀ a : ℝ, 0 ≤ a → μ {ω | ENNReal.ofReal a < SWEExtendedRadius.radius T eps (Y ω)} ≤
      ENNReal.ofReal (Real.exp (-R*a^2)))
    (hcontrol : ∀ᵐ ω ∂μ, ∀ f : H, ‖Y ω - T f‖ ≤ eps →
      ‖W ω‖^2 ≤ Real.exp (2*R*(D+accuracy)) * Real.exp ((1-eta)*R*‖f‖^2)) :
    (∀ᵐ ω ∂μ, SWEExtendedRadius.radius T eps (Y ω) < ∞) ∧
    (∀ᵐ ω ∂μ, ∃ f : H, ‖Y ω - T f‖ ≤ eps ∧
      ‖f‖ = (SWEExtendedRadius.radius T eps (Y ω)).toReal) ∧
    Integrable (fun ω => ‖W ω‖^2) μ ∧
    (∫ ω, ‖W ω‖^2 ∂μ) ≤ Real.exp (2*R*(D+accuracy))/eta := by
  obtain ⟨hm, hf, hmin, hdom⟩ := feature_radius_controlwise μ T hT Y hY W heps hR htail hcontrol
  obtain ⟨_, hi, hb⟩ := observable_square_integrable_bound μ
    (fun ω => SWEExtendedRadius.radius T eps (Y ω)) hm W hW hR heta heta1 htail hdom
  exact ⟨hf, hmin, hi, hb⟩

/-- A uniform bound on the feature norm controls the absolute potential.
For cutoff potentials, the feature norm estimate is a separate input. -/
theorem cutoff_feature_potential_bound {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (K : ℝ × ℝ → H) (cylinder : Set (ℝ × ℝ)) (f : H) (C : ℝ)
    (hK : ∀ ξ ∈ cylinder, ‖K ξ‖ ≤ C) :
    ∀ ξ ∈ cylinder, |@inner ℝ H _ (K ξ) f| ≤ C * ‖f‖ := by
  intro ξ hξ
  exact (abs_real_inner_le_norm (K ξ) f).trans
    (mul_le_mul_of_nonneg_right (hK ξ hξ) (norm_nonneg f))

end SWER5
