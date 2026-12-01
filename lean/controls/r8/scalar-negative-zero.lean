import SWEExactMomentsR8.Scalar
open SWEStaticScalar
-- The imported positivity theorem itself refutes the zero-value claim.
example : staticD (1/2) 1 = 0 := by
  have hne : staticD (1/2) 1 ≠ 0 :=
    ne_of_gt (staticD_pos (by norm_num) (by norm_num) (by norm_num))
  simp only [hne]
