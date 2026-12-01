module

public import SWEExactMomentsR6.WaveRoughBound
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

@[expose] public section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace SWEColored

/-- The four powers in the cutoff error of (5.14), in their printed order. -/
noncomputable def cutoffTailError (α β δ : ℝ) (N : ℕ) : ℝ :=
  ((N : ℝ) ^ (-β / 2)) ^ (1 / (3 - α)) +
  ((N : ℝ) ^ (-δ / 2)) ^ (1 / (3 - α)) +
  ((N : ℝ) ^ (-α / 2)) ^ (1 / 3 : ℝ) +
  ((N : ℝ) ^ (-δ / 2)) ^ (1 / (3 - α - δ))

/-- The four printed powers tend to zero for the permitted choice of δ. -/
theorem cutoffTailError_tendsto_zero {α β δ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hδ : 0 < δ)
    (hδlim : δ < min (1 - α) (1 - β)) :
    Tendsto (cutoffTailError α β δ) atTop (𝓝 0) := by
  have hδα := hδlim.trans_le (min_le_left (1 - α) (1 - β))
  have hpow (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
      Tendsto (fun N : ℕ => ((N : ℝ) ^ (-a / 2)) ^ (1 / b)) atTop (𝓝 0) := by
    have he (N : ℕ) : ((N : ℝ) ^ (-a / 2)) ^ (1 / b) = (N : ℝ) ^ (-(a / 2 / b)) := by
      rw [← Real.rpow_mul (Nat.cast_nonneg N)]
      congr 1
      ring
    simp_rw [he]
    exact (tendsto_rpow_neg_atTop (by positivity : 0 < a / 2 / b)).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have h₁ := hpow β (3 - α) hβ (by linarith)
  have h₂ := hpow δ (3 - α) hδ (by linarith)
  have h₃ := hpow α 3 hα (by norm_num)
  have h₄ := hpow δ (3 - α - δ) hδ (by linarith)
  unfold cutoffTailError
  simpa only [add_zero] using ((h₁.add h₂).add h₃).add h₄

/-- The covariance log decomposition in (5.13), on the actual cutoff and
discarded covariances of the model. -/
def CutoffLogSplit : Prop :=
  ∀ (α β : ℝ), α ∈ Ioo (0 : ℝ) 1 → β ∈ Ioo (0 : ℝ) 1 →
    ∀ (N : ℕ), 2 ≤ N → ∀ R : ℝ, 0 < R →
      Real.log (pairingMomentSeries R (coloredCovariance α β)).toReal ≤
        Real.log (pairingMomentSeries R (cutoffCovariance α β N)).toReal +
        Real.log (pairingMomentSeries R (covarianceTail α β N)).toReal

/-- The quantitative estimate in (5.14), with positive constants depending
on the three exponents and independent of R and N. -/
def CutoffTailEstimate : Prop :=
  ∀ (α β δ : ℝ), α ∈ Ioo (0 : ℝ) 1 → β ∈ Ioo (0 : ℝ) 1 →
    0 < δ → δ < min (1 - α) (1 - β) →
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ (N : ℕ), 2 ≤ N → ∀ R : ℝ, 0 < R →
        Real.log (pairingMomentSeries R (covarianceTail α β N)).toReal / R ≤
          Real.log c₁ / R + c₂ * cutoffTailError α β δ N

/-- Both the cutoff and discarded series are finite at every positive
radius under the full rough estimate. -/
theorem cutoff_pairingMomentSeries_finite {α β : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hβ : β ∈ Ioo (0 : ℝ) 1) (hrough : RoughMomentBound)
    {N : ℕ} (hN : 2 ≤ N) {R : ℝ} (hR : 0 < R) :
    pairingMomentSeries R (cutoffCovariance α β N) < ∞ ∧
      pairingMomentSeries R (covarianceTail α β N) < ∞ := by
  obtain ⟨C, K, _, _, hbound⟩ :=
    pairingMomentSeries_full_rough hα.1 hα.2 hβ.1 hβ.2 hrough
  have hfull : pairingMomentSeries R (coloredCovariance α β) < ∞ :=
    (hbound R hR).trans_lt ENNReal.ofReal_lt_top
  exact ⟨(pairingMomentSeries_mono R (cutoffCovariance_le hN α β)).trans_lt hfull,
    (pairingMomentSeries_mono R (fun z => tsub_le_self :
      ∀ z, covarianceTail α β N z ≤ coloredCovariance α β z)).trans_lt hfull⟩

/-- The cutoff error can be made arbitrarily small in the normalized full
log rate, with simultaneous thresholds on N and R. -/
theorem pairingMomentSeries_full_le_cutoff_eventually {α β : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (hβ : β ∈ Ioo (0 : ℝ) 1)
    (hsplit : CutoffLogSplit) (htail : CutoffTailEstimate)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∃ R₀ : ℝ, 0 < R₀ ∧
      ∀ N : ℕ, N₀ ≤ N → ∀ R : ℝ, R₀ ≤ R →
        Real.log (pairingMomentSeries R (coloredCovariance α β)).toReal / (2 * R) ≤
          Real.log (pairingMomentSeries R (cutoffCovariance α β N)).toReal / (2 * R) + ε := by
  let δ := min (1 - α) (1 - β) / 2
  have hmin : 0 < min (1 - α) (1 - β) := lt_min (sub_pos.mpr hα.2) (sub_pos.mpr hβ.2)
  have hδ : 0 < δ := half_pos hmin
  have hδlim : δ < min (1 - α) (1 - β) := by dsimp [δ]; linarith
  obtain ⟨c₁, c₂, _, _, hbound⟩ := htail α β δ hα hβ hδ hδlim
  have hNlim : Tendsto (fun N : ℕ => c₂ * cutoffTailError α β δ N) atTop (𝓝 0) := by
    simpa only [mul_zero] using (cutoffTailError_tendsto_zero hα.1 hβ.1 hδ hδlim).const_mul c₂
  have hRlim : Tendsto (fun R : ℝ => Real.log c₁ / R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  obtain ⟨n, hn⟩ := eventually_atTop.1 (hNlim.eventually (eventually_lt_nhds hε))
  obtain ⟨r, hr⟩ := eventually_atTop.1 (hRlim.eventually (eventually_lt_nhds hε))
  refine ⟨max n 2, le_max_right _ _, max r 1, zero_lt_one.trans_le (le_max_right _ _), ?_⟩
  intro N hN R hR
  have hN₂ : 2 ≤ N := (le_max_right _ _).trans hN
  have hRpos : 0 < R := zero_lt_one.trans_le ((le_max_right _ _).trans hR)
  have hNerr := hn N ((le_max_left _ _).trans hN)
  have hRerr := hr R ((le_max_left _ _).trans hR)
  have hbound' := hbound N hN₂ R hRpos
  have ht : Real.log (pairingMomentSeries R (covarianceTail α β N)).toReal / (2 * R) ≤ ε := by
    rw [mul_comm (2 : ℝ) R, ← div_div]
    linarith
  have hs := div_le_div_of_nonneg_right (hsplit α β hα hβ N hN₂ R hRpos)
    (mul_nonneg zero_le_two hRpos.le)
  rw [add_div] at hs
  exact hs.trans (add_le_add_right ht _)

end SWEColored
