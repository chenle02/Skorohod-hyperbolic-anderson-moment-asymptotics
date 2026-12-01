import SWEExactMomentsR3.Modification
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
open MeasureTheory Filter
open scoped Topology ENNReal
open SWEExactMomentsR3.Modification
set_option autoImplicit false

noncomputable def diag (t ω : ℝ) : ℝ := if ω = t then 1 else 0

lemma diag_ae (t : ℝ) : diag t =ᵐ[volume] fun _ => 0 := by
  filter_upwards [volume.ae_ne t] with ω hω
  simp [diag, hω]

lemma zeroLimit_zero (p : ℝ × ℝ) : zeroLimit (fun _ (_ : ℝ × ℝ) => (0 : ℝ)) p = 0 := by
  have h : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  unfold zeroLimit
  rw [ite_eq_left ⟨0, h⟩]
  exact h.limUnder_eq

-- The target differs from zero on a parameter-dependent null singleton.
-- This consumes the actual theorem rather than assuming a joint version.
example : Measurable (zeroLimit (fun _ (_ : ℝ × ℝ) => (0 : ℝ))) ∧
    ∀ t : ℝ, (fun ω => zeroLimit (fun _ (_ : ℝ × ℝ) => (0 : ℝ)) (t,ω)) =ᵐ[volume] diag t := by
  apply zeroLimit_modification_L2 _ diag
  · exact fun _ => measurable_const
  · intro t
    exact Measurable.ite (measurableSet_singleton t) measurable_const measurable_const
  · intro t n
    have he : (fun ω => ‖(0 : ℝ) - diag t ω‖^2) =ᵐ[volume] fun _ => 0 := by
      filter_upwards [diag_ae t] with ω hω
      simp [hω]
    exact (integrable_congr he).2 (integrable_zero _ _ _)
  · intro t
    have he (n : ℕ) : (∫ ω, ‖(0 : ℝ) - diag t ω‖^2 ∂volume) = 0 := by
      have hsq : (fun ω => ‖(0 : ℝ) - diag t ω‖^2) =ᵐ[volume] fun _ => 0 := by
        filter_upwards [diag_ae t] with ω hω
        simp [hω]
      simpa using integral_congr_ae hsq
    simp_rw [he 0]
    exact summable_zero

-- The legitimate conclusion has the parameter outside AE.
example : ∀ t : ℝ, ∀ᵐ ω ∂volume, (0 : ℝ) = diag t ω := by
  exact fun t => (diag_ae t).symm

-- A common exceptional null set for all parameters is impossible here.
lemma no_common_null : ¬ (∀ᵐ ω ∂volume, ∀ t : ℝ, (0 : ℝ) = diag t ω) := by
  intro h
  have hf : ∀ᵐ ω : ℝ ∂volume, False := h.mono fun ω hω => by
    have hh := hω ω
    norm_num [diag] at hh
  have hz : (volume : Measure ℝ) = 0 := by simpa using hf
  have hbad := congrArg (fun m : Measure ℝ => m (Set.Icc 0 1)) hz
  norm_num at hbad

-- Deliberate corruption: exchange forall-parameter and almost-everywhere.
example : ∀ᵐ ω ∂volume, ∀ t : ℝ, (0 : ℝ) = diag t ω := by
  simp only [iff_false_intro no_common_null]
