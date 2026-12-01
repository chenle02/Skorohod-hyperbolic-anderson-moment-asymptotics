module

public import SWEExactMomentsR6.OrderedFeatureTransport
public import SWEExactMomentsR6.WaveMomentModel
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Tactic

@[expose] public section
set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace SWEColored

variable {α β : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- One cutoff feature coordinate has both positive scales in the paper's band. -/
def cutoffFeatureSet (N : ℕ) : Set FeatureIndex :=
  {e | (e.1.1 : ℝ) ∈ Icc (1 / (N : ℝ)) (N : ℝ) ∧
       (e.2.1 : ℝ) ∈ Icc (1 / (N : ℝ)) (N : ℝ)}

theorem measurableSet_cutoffFeatureSet (N : ℕ) : MeasurableSet (cutoffFeatureSet N) := by
  have ht : Measurable (fun e : FeatureIndex => (e.1.1 : ℝ)) :=
    measurable_subtype_coe.comp (measurable_fst.comp measurable_fst)
  have hx : Measurable (fun e : FeatureIndex => (e.2.1 : ℝ)) :=
    measurable_subtype_coe.comp (measurable_fst.comp measurable_snd)
  exact (ht measurableSet_Icc).inter (hx measurableSet_Icc)

/-- Display (3.12) on the common model's endpoint, with the transported kernel
and the degree-zero constant split off. The series converges in real L². -/
def WaveMomentModel.AttenuatedChaosExpansion (M : WaveMomentModel α β Ω P)
    (hα : 0 < α) (hα₁ : α < 1) (hβ : 0 < β) (hβ₁ : β < 1) : Prop :=
  letI := M.probability
  ∀ (R p : ℝ) (hR : 0 < R) (_hp : 2 ≤ p),
    ∃ hU : MemLp (M.endpoint (attenuatedCovariance α β p) R) 2 P,
      HasSum (fun k : ℕ =>
        (R ^ (3 * ((k + 1 : ℕ) : ℝ) / 2) * (p - 1) ^ (-((k + 1 : ℕ) : ℝ) / 2)) •
          M.wienerIntegral (k + 1) (orderedFeatureTensor hα hα₁ hβ hβ₁ hR (k + 1)))
        (hU.toLp (M.endpoint (attenuatedCovariance α β p) R) - Lp.const 2 P 1)

/-- At order two the covariance is full and the attenuation factor is one. -/
theorem WaveMomentModel.fullChaosExpansion (M : WaveMomentModel α β Ω P)
    {hα : 0 < α} {hα₁ : α < 1} {hβ : 0 < β} {hβ₁ : β < 1}
    (hChaos : M.AttenuatedChaosExpansion hα hα₁ hβ hβ₁) {R : ℝ} (hR : 0 < R) :
    letI := M.probability
    ∃ hU : MemLp (M.endpoint (coloredCovariance α β) R) 2 P,
      HasSum (fun k : ℕ =>
        (R ^ (3 * ((k + 1 : ℕ) : ℝ) / 2)) •
          M.wienerIntegral (k + 1) (orderedFeatureTensor hα hα₁ hβ hβ₁ hR (k + 1)))
        (hU.toLp (M.endpoint (coloredCovariance α β) R) - Lp.const 2 P 1) := by
  simpa only [attenuatedCovariance_two, show (2 : ℝ) - 1 = 1 by norm_num,
    Real.one_rpow, mul_one] using hChaos R 2 hR le_rfl

end SWEColored
