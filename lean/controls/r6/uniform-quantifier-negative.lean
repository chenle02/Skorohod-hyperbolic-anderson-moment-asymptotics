module
import SWEExactMomentsR6.LimitControls
set_option autoImplicit false
open Filter Topology
open SWER6LimitControls
example : ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R → ∀ p : ℝ, 2 ≤ p → |pointwiseOnly R p| < 1 / 2 := by
  simp only [iff_false_intro pointwiseOnly_not_uniform]
