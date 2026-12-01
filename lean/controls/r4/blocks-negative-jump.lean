import SWEExactMomentsR4.Blocks
set_option autoImplicit false

-- Positive.lean derives E1=4 from E0=1,J0=4,k0=0.
-- Dropping the finite jump factor is false even with zero block growth.
example : (4:ℝ) ≤ 1 * Real.exp 0 := by
  norm_num
