import SWEExactMomentsR8.Scalar
open SWEStaticScalar
-- The imported nonattainment theorem refutes every positive-radius witness.
example : ∃ r : ℝ, 0 < r ∧ (0:ℝ)*Real.sqrt 1*r^(((1:ℝ)/2)/4)-r = staticInner (1/2) 1 0 := by
  have hno : ¬ ∃ r : ℝ, 0 < r ∧ (0:ℝ)*Real.sqrt 1*r^(((1:ℝ)/2)/4)-r = staticInner (1/2) 1 0 := by
    rintro ⟨r, hr, he⟩
    exact (staticInner_zero_not_attained (1/2) 1 hr) he
  simp only [hno]
