module
import SWEExactMomentsR2
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
open scoped BigOperators
noncomputable def swapWeight (π : Equiv.Perm (Fin 2)) : ℝ :=
  if π = Equiv.swap (0 : Fin 2) 1 then 1 else 0
theorem one_ne_swap : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
example : (∑ σ : Equiv.Perm (Fin 2), ∑ τ : Equiv.Perm (Fin 2), swapWeight (τ⁻¹ * σ)) = 2 := by
  rw [SWEExactMomentsR2.permutation_matching_sum]
  norm_num [swapWeight, Finset.sum_ite_eq']
example : (∑ σ : Equiv.Perm (Fin 2), swapWeight (σ⁻¹ * σ)) = 0 := by
  norm_num [swapWeight, one_ne_swap, Finset.sum_ite_eq']
