import Mathlib
import SWEExactMomentsR2.FinitePairing



noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace SWECompanionAudit.SWEExactMomentsR2

/-- Each matching in a finite group occurs once for each choice of the
second permutation. No sign assumption on the matching weight is needed. -/
theorem matching_sum {G : Type*} [Group G] [Fintype G] (w : G → ℝ) :
    (∑ σ : G, ∑ τ : G, w (τ⁻¹ * σ)) =
      (Fintype.card G : ℝ) * ∑ π : G, w π := by
  exact _root_.SWEExactMomentsR2.matching_sum w
/-- The full permutation pairing sum has multiplicity n!, including n=0.
This does not replace the remaining sum by its identity matching. -/
theorem permutation_matching_sum (n : ℕ) (w : Equiv.Perm (Fin n) → ℝ) :
    (∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n), w (τ⁻¹ * σ)) =
      (Nat.factorial n : ℝ) * ∑ π : Equiv.Perm (Fin n), w π := by
  exact _root_.SWEExactMomentsR2.permutation_matching_sum n w
/-- Independent color permutations contribute m! n! matching multiplicity. -/
theorem mixed_matching_sum (m n : ℕ)
    (w : (Equiv.Perm (Fin m) × Equiv.Perm (Fin n)) → ℝ) :
    (∑ σ, ∑ τ, w (τ⁻¹ * σ)) =
      ((Nat.factorial m : ℝ) * (Nat.factorial n : ℝ)) * ∑ π, w π := by
  exact _root_.SWEExactMomentsR2.mixed_matching_sum m n w
/-- Choosing the color positions cancels the total-order factorial. -/
theorem mixed_choose_normalization (m n : ℕ) :
    ((Nat.choose (m+n) m : ℝ) / (Nat.factorial (m+n) : ℝ)) =
      1 / ((Nat.factorial m : ℝ) * (Nat.factorial n : ℝ)) := by
  exact _root_.SWEExactMomentsR2.mixed_choose_normalization m n
/-- The actual mixed variance coefficient: the two symmetrization
coefficients multiplied by the mixed isometry factorial leave 1/(m! n!).
The analytic isometry itself is not asserted here. -/
theorem mixed_variance_coefficient (m n : ℕ) :
    ((Nat.factorial m : ℝ) * (Nat.factorial n : ℝ)) *
      ((Nat.choose (m+n) m : ℝ) / (Nat.factorial (m+n) : ℝ)) ^ 2 =
      1 / ((Nat.factorial m : ℝ) * (Nat.factorial n : ℝ)) := by
  exact _root_.SWEExactMomentsR2.mixed_variance_coefficient m n
end SWECompanionAudit.SWEExactMomentsR2
