module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace SWEExactMomentsR2

/-- Each matching in a finite group occurs once for each choice of the
second permutation. No sign assumption on the matching weight is needed. -/
theorem matching_sum {G : Type*} [Group G] [Fintype G] (w : G → ℝ) :
    (∑ σ : G, ∑ τ : G, w (τ⁻¹ * σ)) =
      (Fintype.card G : ℝ) * ∑ π : G, w π := by
  classical
  rw [Finset.sum_comm]
  have h (τ : G) : (∑ σ : G, w (τ⁻¹ * σ)) = ∑ π : G, w π :=
    Fintype.sum_equiv (Equiv.mulLeft τ⁻¹) _ w (fun _ => rfl)
  simp_rw [h]
  simp

/-- The full permutation pairing sum has multiplicity n!, including n=0.
This does not replace the remaining sum by its identity matching. -/
theorem permutation_matching_sum (n : ℕ) (w : Equiv.Perm (Fin n) → ℝ) :
    (∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n), w (τ⁻¹ * σ)) =
      (Nat.factorial n : ℝ) * ∑ π : Equiv.Perm (Fin n), w π := by
  simpa [Fintype.card_perm] using matching_sum w

/-- Independent color permutations contribute m! n! matching multiplicity. -/
theorem mixed_matching_sum (m n : ℕ)
    (w : (Equiv.Perm (Fin m) × Equiv.Perm (Fin n)) → ℝ) :
    (∑ σ, ∑ τ, w (τ⁻¹ * σ)) =
      ((Nat.factorial m : ℝ) * (Nat.factorial n : ℝ)) * ∑ π, w π := by
  simpa [Fintype.card_prod, Fintype.card_perm, Nat.cast_mul] using matching_sum w

/-- Choosing the color positions cancels the total-order factorial. -/
theorem mixed_choose_normalization (m n : ℕ) :
    ((Nat.choose (m+n) m : ℝ) / (Nat.factorial (m+n) : ℝ)) =
      1 / ((Nat.factorial m : ℝ) * (Nat.factorial n : ℝ)) := by
  have hm : (Nat.factorial m : ℝ) ≠ 0 := by positivity
  have hn : (Nat.factorial n : ℝ) ≠ 0 := by positivity
  have hmn : (Nat.factorial (m+n) : ℝ) ≠ 0 := by positivity
  have h : (Nat.choose (m+n) m : ℝ) * (Nat.factorial m : ℝ) *
      (Nat.factorial n : ℝ) = (Nat.factorial (m+n) : ℝ) := by
    exact_mod_cast (by simpa [Nat.add_comm, Nat.mul_comm, Nat.mul_left_comm,
      Nat.mul_assoc] using Nat.add_choose_mul_factorial_mul_factorial n m)
  field_simp
  exact h

/-- The actual mixed variance coefficient: the two symmetrization
coefficients multiplied by the mixed isometry factorial leave 1/(m! n!).
The analytic isometry itself is not asserted here. -/
theorem mixed_variance_coefficient (m n : ℕ) :
    ((Nat.factorial m : ℝ) * (Nat.factorial n : ℝ)) *
      ((Nat.choose (m+n) m : ℝ) / (Nat.factorial (m+n) : ℝ)) ^ 2 =
      1 / ((Nat.factorial m : ℝ) * (Nat.factorial n : ℝ)) := by
  rw [mixed_choose_normalization]
  have hm : (Nat.factorial m : ℝ) ≠ 0 := by positivity
  have hn : (Nat.factorial n : ℝ) ≠ 0 := by positivity
  field_simp

end SWEExactMomentsR2
