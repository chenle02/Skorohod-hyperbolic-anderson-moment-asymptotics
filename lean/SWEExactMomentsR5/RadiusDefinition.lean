module
public import SWEExactMomentsR5.MinimumFeasible
public import SWEExactMomentsR5.CompactRadius
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
@[expose] public section
set_option autoImplicit false
namespace SWEExtendedRadius
open scoped ENNReal
open Set MeasureTheory
variable {H B : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [NormedAddCommGroup B] [NormedSpace ℝ B]
noncomputable def radius (T : H →L[ℝ] B) (eps : ℝ) (z : B) : ℝ≥0∞ :=
  ⨅ f : H, ⨅ (_ : ‖z - T f‖ ≤ eps), ENNReal.ofReal ‖f‖
theorem radius_empty (T : H →L[ℝ] B) (eps : ℝ) (z : B)
    (hne : ¬ ∃ f : H, ‖z - T f‖ ≤ eps) : radius T eps z = ⊤ := by
  apply le_antisymm le_top
  exact le_iInf fun f => le_iInf fun hf => (hne ⟨f, hf⟩).elim
theorem radius_le_control (T : H →L[ℝ] B) (eps : ℝ) (z : B) (f : H)
    (hf : ‖z - T f‖ ≤ eps) : radius T eps z ≤ ENNReal.ofReal ‖f‖ :=
  iInf_le_of_le f (iInf_le _ hf)
theorem radius_minimum (T : H →L[ℝ] B) (eps : ℝ) (z : B)
    (hne : ∃ f : H, ‖z - T f‖ ≤ eps) :
    ∃ f : H, ‖z - T f‖ ≤ eps ∧ radius T eps z = ENNReal.ofReal ‖f‖ := by
  obtain ⟨f, hf, hmin⟩ := SWERadius.minimum_feasible T z eps hne
  refine ⟨f, hf, le_antisymm (radius_le_control T eps z f hf) ?_⟩
  exact le_iInf fun g => le_iInf fun hg => ENNReal.ofReal_le_ofReal (hmin g hg)
theorem radius_sublevel (T : H →L[ℝ] B) (eps : ℝ) (z : B) (a : ℝ) (ha : 0 ≤ a) :
    radius T eps z ≤ ENNReal.ofReal a ↔ ∃ f : H, ‖f‖ ≤ a ∧ ‖z - T f‖ ≤ eps := by
  constructor
  · intro h
    by_cases hne : ∃ f : H, ‖z - T f‖ ≤ eps
    · obtain ⟨f, hf, he⟩ := radius_minimum T eps z hne
      rw [he] at h
      exact ⟨f, (ENNReal.ofReal_le_ofReal_iff ha).mp h, hf⟩
    · rw [radius_empty T eps z hne] at h
      simpa using h
  · rintro ⟨f, hf, he⟩
    exact (radius_le_control T eps z f he).trans (ENNReal.ofReal_le_ofReal hf)
theorem radius_measurable [MeasurableSpace B] [BorelSpace B]
    (T : H →L[ℝ] B) (hT : IsCompactOperator T) (eps : ℝ) (heps : 0 ≤ eps) :
    Measurable (radius T eps) := by
  apply measurable_of_Iic
  intro a
  by_cases ha : a = ⊤
  · simp [ha]
  · have hs := (SWERadiusCompact.approximation_sublevel_closed T hT a.toReal eps heps).measurableSet
    have he : radius T eps ⁻¹' Iic a =
        {z : B | ∃ f : H, ‖f‖ ≤ a.toReal ∧ ‖z - T f‖ ≤ eps} := by
      ext z
      change radius T eps z ≤ a ↔ _
      conv_lhs => rw [← ENNReal.ofReal_toReal ha]
      exact radius_sublevel T eps z a.toReal ENNReal.toReal_nonneg
    rw [he]
    exact hs
end SWEExtendedRadius

namespace SWEExtendedRadius
open scoped ENNReal
theorem zero_map_empty : radius (0 : ℝ →L[ℝ] ℝ) 0 1 = ⊤ := by
  apply radius_empty
  norm_num
theorem zero_map_feasible : radius (0 : ℝ →L[ℝ] ℝ) 0 0 = 0 := by
  have h := radius_le_control (0 : ℝ →L[ℝ] ℝ) 0 0 0 (by norm_num)
  norm_num at h
  exact h
end SWEExtendedRadius

