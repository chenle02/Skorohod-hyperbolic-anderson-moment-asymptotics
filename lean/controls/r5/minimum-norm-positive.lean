import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Normed.Module.Convex
example : ∃ f : ℝ, ‖(2:ℝ) - ContinuousLinearMap.id ℝ ℝ f‖ ≤ 1 ∧
    ∀ g : ℝ, ‖(2:ℝ) - ContinuousLinearMap.id ℝ ℝ g‖ ≤ 1 → ‖f‖ ≤ ‖g‖ := by
  refine ⟨1, by norm_num, ?_⟩
  intro g hg
  simp only [ContinuousLinearMap.id_apply, Real.norm_eq_abs] at *
  have := (abs_le.mp hg).2
  have hab := le_abs_self g
  norm_num
  linarith
example : ¬ ∃ f : ℝ, ‖(1:ℝ) - (0 : ℝ →L[ℝ] ℝ) f‖ ≤ 0 := by
  norm_num
