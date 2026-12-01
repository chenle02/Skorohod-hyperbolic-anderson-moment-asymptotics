module
import SWEExactMomentsR2
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
open scoped BigOperators
example : ((Nat.factorial 2 : ℝ) * (Nat.factorial 1 : ℝ)) *
    ((Nat.choose (2+1) 2 : ℝ) / (Nat.factorial (2+1) : ℝ)) ^ 2 = 1 := by
  norm_num [Nat.factorial]
