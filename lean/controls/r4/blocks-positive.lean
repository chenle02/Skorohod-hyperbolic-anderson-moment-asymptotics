import SWEExactMomentsR4.Blocks
open SWEExactMomentsR4 Blocks Filter Set
open scoped Topology
set_option autoImplicit false
noncomputable section

example : blockProduct ({0} : Finset ℕ) (fun _ => 1) (fun _ => 1) (fun _ => 1) 1 2 = 1 := by
  norm_num [blockProduct]

example : lowerPrefactor ({0} : Finset ℕ) (fun _ => 1) (fun _ => 1) 1 *
    Real.exp (2 * blockRate ({0} : Finset ℕ) (fun _ => 1) (fun _ => 1)) ≤
    blockProduct ({0} : Finset ℕ) (fun _ => 1) (fun _ => 1) (fun _ => 1) 1 2 :=
  blockProduct_lower _ _ _ _ _ _ (by simp)

example : Tendsto (fun R : ℝ => Real.log (blockProduct (∅ : Finset ℕ)
    (fun _ => 1) (fun _ => 1) (fun _ => 0) 1 R)/R) atTop (𝓝 0) := by
  simpa [blockRate] using blockProduct_log_limit (∅ : Finset ℕ)
    (fun _ => 1) (fun _ => 1) (fun _ => 0) 1 (by simp) (by simp) (by simp) (by norm_num)

example : Tendsto (fun R : ℝ => Real.log (blockProduct ({0} : Finset ℕ)
    (fun _ => 3) (fun _ => 1) (fun _ => 0) 1 R)/R) atTop (𝓝 0) := by
  simpa [blockRate] using blockProduct_log_limit ({0} : Finset ℕ)
    (fun _ => 3) (fun _ => 1) (fun _ => 0) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example : (if (1:ℕ)=0 then (1:ℝ) else 4) ≤
    (if (0:ℕ)=0 then (1:ℝ) else 4) * (∏ _i ∈ Finset.range 1, (4:ℝ)) *
      Real.exp (∑ _i ∈ Finset.range 1, (0:ℝ)) := by
  exact jump_chain_upper 1 (fun i => if i=0 then (1:ℝ) else 4)
    (fun _ => 4) (fun _ => 0) (by norm_num) (by
      intro i hi
      have hi0 : i=0 := by omega
      subst i
      norm_num)

example (v : ℝ) : Tendsto (fun R : ℝ => Real.log (Real.exp v)/R) atTop (𝓝 0) := by
  simpa using log_fixed_exponential_limit (Real.exp v) 0 (Real.exp_pos _)

-- A real two-block family with a nontrivial jump; the last potential is duplicated.
def lambdaControl (_ : Bool) (i : ℕ) : ℝ := if i=0 then 0 else 1
def jumpControl (i : ℕ) : ℝ := if i=0 then 1 else 0
def potentialControl (_ : Bool) (_ : ℝ) (i : ℕ) (_ : ℝ) : ℝ := if i=0 then 1 else 0

example : ∀ ε > 0, ∃ Rε : ℝ, 1 ≤ Rε ∧ ∀ R, Rε ≤ R → ∀ _v : Bool,
    Real.log 2 / R ≤ (1 + Real.sqrt 2) + ε := by
  have h := uniform_energy_log_upper (H := ℝ) 2 1 1 1 jumpControl (fun i => (i : ℝ)) lambdaControl
    (fun _ _ _ => 1) (fun _ _ _ => 0) (fun _ _ _ => 1) potentialControl (fun _ _ => 2)
    (by norm_num) (by norm_num) (by norm_num)
    (by intro v i hi; dsimp [lambdaControl]; split_ifs <;> norm_num)
    (by intro i hi; dsimp [jumpControl]; split_ifs <;> norm_num)
    (by intro i hi; exact_mod_cast Nat.le_succ i)
    (by
      intro v R hR i hi
      exact (continuous_const : Continuous (fun _t : ℝ =>
        Energy.energy R (lambdaControl v i) 1 (1:ℝ) 0 1 (if i=0 then 1 else 0))).continuousOn)
    (by
      intro v R hR i hi t ht
      simp only [Energy.energy, potentialControl, norm_zero, zero_pow (by norm_num : (2:ℕ) ≠ 0), zero_div, zero_add,
        norm_one, one_pow, mul_one, inner_zero_right, mul_zero]
      exact hasDerivAt_const _ _)
    (by intro v R hR i hi t ht; dsimp [potentialControl,lambdaControl]; split_ifs <;> norm_num)
    (by intro v i hi; interval_cases i <;> norm_num [lambdaControl,jumpControl])
    (by intro v R hR i hi; interval_cases i <;> norm_num [potentialControl,jumpControl])
    (by intro v R hR; norm_num [Energy.energy,lambdaControl,potentialControl]; linarith)
    (by intro v R hR; norm_num [Energy.energy,lambdaControl,potentialControl])
    (by intros; norm_num)
  have htwo : (1:ℝ)+1=2 := by norm_num
  simpa [Finset.sum_range_succ,lambdaControl,htwo] using h
