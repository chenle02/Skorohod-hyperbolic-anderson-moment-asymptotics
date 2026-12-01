module
import SWEExactMomentsR2
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
open scoped BigOperators
example : ((Nat.factorial 2 : ℝ) * (Nat.factorial 1 : ℝ)) *
    ((Nat.choose (2+1) 2 : ℝ) / (Nat.factorial (2+1) : ℝ)) ^ 2 = 1/2 := by
  norm_num [Nat.factorial]
example : ((Nat.choose (0+0) 0 : ℝ) / (Nat.factorial (0+0) : ℝ)) = 1 := by
  norm_num [Nat.factorial]
example : (∑ σ : Equiv.Perm (Fin 0), ∑ τ : Equiv.Perm (Fin 0), (-3 : ℝ)) = -3 := by
  simpa using SWEExactMomentsR2.permutation_matching_sum 0 (fun _ => (-3 : ℝ))
example : ((Nat.factorial 0 : ℝ) * (Nat.factorial 3 : ℝ)) *
    ((Nat.choose (0+3) 0 : ℝ) / (Nat.factorial (0+3) : ℝ)) ^ 2 = 1/6 := by
  simpa [Nat.factorial] using SWEExactMomentsR2.mixed_variance_coefficient 0 3
example : (∑ σ : Equiv.Perm (Fin 2), ∑ τ : Equiv.Perm (Fin 2),
    (if τ⁻¹ * σ = Equiv.swap (0 : Fin 2) 1 then (-1 : ℝ) else 0)) = -2 := by
  have h := SWEExactMomentsR2.permutation_matching_sum 2
    (fun π => if π = Equiv.swap (0 : Fin 2) 1 then (-1 : ℝ) else 0)
  norm_num [Finset.sum_ite_eq'] at h
  exact h
