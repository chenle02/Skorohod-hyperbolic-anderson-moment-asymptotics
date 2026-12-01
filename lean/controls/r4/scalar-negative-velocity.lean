module
public import SWEExactMomentsR4.ScalarODE
public import Mathlib.Tactic.NormNum

set_option autoImplicit false
@[expose] public section
noncomputable section
open Set
open SWEExactMomentsR4.ScalarODE
namespace ScalarControl

theorem positive_exponential (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    Real.cosh (2 * t) ≤ Real.exp (2 * t) := by
  have hq (x : ℝ) : HasDerivAt (fun x : ℝ => Real.exp (2 * x))
      (2 * Real.exp (2 * x)) x := by
    convert ((hasDerivAt_id x).const_mul 2).exp using 1
    · funext y; rfl
    · dsimp; ring
  have hp (x : ℝ) : HasDerivAt (fun x : ℝ => 2 * Real.exp (2 * x))
      (4 * Real.exp (2 * x)) x := by
    convert (hq x).const_mul 2 using 1; ring
  have h := cosh_lower_of_second_order
    (q := fun x => Real.exp (2 * x)) (p := fun x => 2 * Real.exp (2 * x))
    (r := fun x => 4 * Real.exp (2 * x)) (a := 0) (b := 1) (c := 2)
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn)
    ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).continuousOn)
    (fun x _ => hq x) (fun x _ => hp x)
    (by intro x _; norm_num)
    (by norm_num) t ht
  simpa using h

theorem zero_rate (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    (3 : ℝ) * Real.cosh (0 * t) ≤ 3 := by
  have h := cosh_lower_of_second_order
    (q := fun _ => 3) (p := fun _ => 0) (r := fun _ => 0)
    (a := 0) (b := 1) (c := 0)
    continuousOn_const continuousOn_const
    (fun x _ => hasDerivAt_const x 3) (fun x _ => hasDerivAt_const x 0)
    (by intro x _; norm_num) (by norm_num) t ht
  simpa only [sub_zero] using h

/-- This q is increasing but has strictly negative second derivative. -/
def q (x : ℝ) : ℝ := 2 - Real.exp (-x)
def p (x : ℝ) : ℝ := Real.exp (-x)
def r (x : ℝ) : ℝ := -Real.exp (-x)

theorem q_derivative (x : ℝ) : HasDerivAt q (p x) x := by
  convert (hasDerivAt_const x 2).sub ((hasDerivAt_id x).neg.exp) using 1
  · funext t; rfl
  · dsimp [p]; ring

theorem p_derivative (x : ℝ) : HasDerivAt p (r x) x := by
  convert (hasDerivAt_id x).neg.exp using 1
  · funext t; rfl
  · dsimp [r]; ring

theorem negative_beta_inequality (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
    (1 : ℝ) ^ 2 * (-1) * q x ≤ r x := by
  have he : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hx.1])
  dsimp [q, r]
  nlinarith

theorem nonpositive_branch (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 1 ≤ q t := by
  have h := cosh_lower_with_positive_part (q := q) (p := p) (r := r)
    (a := 0) (b := 1) (R := 1) (beta := -1)
    ((continuous_const.sub (Real.continuous_exp.comp continuous_id.neg)).continuousOn)
    ((Real.continuous_exp.comp continuous_id.neg).continuousOn)
    (fun x _ => q_derivative x) (fun x _ => p_derivative x)
    negative_beta_inequality (fun x _ => (Real.exp_pos _).le) t ht
  norm_num [q] at h ⊢
  exact h

/-- A decreasing positive energy satisfies the signed c=0 bound even though
its derivative's absolute value is not bounded by zero. -/
theorem signed_upper (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : p t ≤ 1 := by
  have h := exp_upper_of_deriv_le (f := p) (p := r)
    (a := 0) (b := 1) (c := 0)
    ((Real.continuous_exp.comp continuous_id.neg).continuousOn)
    (fun x _ => p_derivative x)
    (by intro x _; dsimp [r]; simpa using (neg_nonpos.mpr (Real.exp_pos (-x)).le)) t ht
  simpa [p] using h

def decreasingAffine (x : ℝ) : ℝ := 1 - x

theorem affine_first_derivative (x : ℝ) :
    HasDerivAt decreasingAffine (-1) x := by
  convert (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x) using 1
  · funext t; rfl
  · norm_num

theorem affine_second_derivative (x : ℝ) :
    HasDerivAt (fun _ : ℝ => (-1 : ℝ)) 0 x := hasDerivAt_const x (-1)

theorem affine_nonnegative (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    0 ≤ decreasingAffine x := by dsimp [decreasingAffine]; linarith [hx.2]

theorem affine_second_order (x : ℝ) : (0 : ℝ) ^ 2 * decreasingAffine x ≤ 0 := by simp

-- q=1-t obeys q''>=0 and is nonnegative on[0,1], but q'(0)=-1.
-- Removing the initial-velocity premise would give this false conclusion.
example : decreasingAffine 0 * Real.cosh (0 * (1 - 0)) ≤ decreasingAffine 1 := by
  norm_num [decreasingAffine]

end ScalarControl
