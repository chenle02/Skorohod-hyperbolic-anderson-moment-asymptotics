module
public import SWEExactMomentsR6.UniformLimits
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
set_option autoImplicit false
@[expose] public section
open Set Filter Topology
namespace SWER6Limits
noncomputable def physicalRadius (θ κ δ t p : ℝ) : ℝ :=
  (θ * ((p - 1) * t ^ δ)) ^ κ⁻¹

theorem physicalRadius_factor (θ κ δ t p : ℝ) (hθ : 0 < θ)
    (ht : 0 < t) (hp : 2 ≤ p) :
    physicalRadius θ κ δ t p = θ ^ κ⁻¹ * (p - 1) ^ κ⁻¹ * t ^ (δ / κ) := by
  have hp0 : 0 ≤ p - 1 := by linarith
  rw [physicalRadius, Real.mul_rpow hθ.le (mul_nonneg hp0 (Real.rpow_nonneg ht.le _)),
    Real.mul_rpow hp0 (Real.rpow_nonneg ht.le _), ← Real.rpow_mul ht.le]
  simp only [div_eq_mul_inv, mul_assoc]

theorem joint_scale_threshold (θ κ δ : ℝ) (hθ : 0 < θ) (hκ : 0 < κ)
    (R₀ : ℝ) (hR₀ : 0 < R₀) :
    ∃ M : ℝ, 0 < M ∧ ∀ t p : ℝ, 0 < t → 2 ≤ p →
      M ≤ (p - 1) * t ^ δ → R₀ ≤ physicalRadius θ κ δ t p := by
  refine ⟨max 1 (R₀ ^ κ / θ), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro t p ht hp hscale
  have hS : R₀ ^ κ / θ ≤ (p - 1) * t ^ δ := (le_max_right _ _).trans hscale
  have hmul : R₀ ^ κ ≤ θ * ((p - 1) * t ^ δ) := by
    have h := (div_le_iff₀ hθ).mp hS
    nlinarith
  have h := Real.rpow_le_rpow (Real.rpow_nonneg hR₀.le κ) hmul (inv_nonneg.mpr hκ.le)
  simpa only [Real.rpow_rpow_inv hR₀.le hκ.ne', physicalRadius] using h

theorem uniform_to_physical_joint (a : ℝ → ℝ → ℝ) (D θ κ δ : ℝ)
    (hθ : 0 < θ) (hκ : 0 < κ)
    (huniform : ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, 0 < R₀ ∧
      ∀ R : ℝ, R₀ ≤ R → ∀ p : ℝ, 2 ≤ p → |a R p - D| < ε) :
    ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧
      ∀ t p : ℝ, 0 < t → 2 ≤ p → M ≤ (p - 1) * t ^ δ →
        |a (physicalRadius θ κ δ t p) p - D| < ε := by
  intro ε hε
  obtain ⟨R₀, hR₀, hbound⟩ := huniform ε hε
  obtain ⟨M, hM, hscale⟩ := joint_scale_threshold θ κ δ hθ hκ R₀ hR₀
  exact ⟨M, hM, fun t p ht hp hS => hbound _ (hscale t p ht hp hS) p hp⟩
end SWER6Limits
