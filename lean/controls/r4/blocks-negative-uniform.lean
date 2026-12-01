import SWEExactMomentsR4.Blocks
open Filter
open scoped Topology
set_option autoImplicit false

-- Each fixed v has normalized log(exp v)/R ->0 (Positive.lean).
-- A prefactor exp(v) cannot supply one threshold for all potential indices v.
example : ∃ R0 : ℝ, 0 < R0 ∧ ∀ R, R0 ≤ R → ∀ v : ℝ,
    Real.log (Real.exp v)/R ≤ 1 := by
  have hn : ¬ (∃ R0 : ℝ, 0 < R0 ∧ ∀ R, R0 ≤ R → ∀ v : ℝ,
      Real.log (Real.exp v)/R ≤ 1) := by
    rintro ⟨R0,hR0,h⟩
    have hb := h R0 le_rfl (2*R0)
    rw [Real.log_exp] at hb
    have he : (2*R0)/R0 = 2 := by field_simp
    rw [he] at hb
    norm_num at hb
  simp only [iff_false_intro hn]
