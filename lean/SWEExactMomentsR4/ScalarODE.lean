module
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

set_option autoImplicit false
@[expose] public section
noncomputable section
open Set
namespace SWEExactMomentsR4.ScalarODE

/-- A signed first-order inequality preserves nonnegativity. Derivatives are
needed only inside the interval, with continuity at its endpoints. -/
theorem nonneg_of_deriv_add_mul_nonneg
    {f p : ℝ → ℝ} {a b c : ℝ}
    (hf : ContinuousOn f (Icc a b))
    (hp : ∀ x ∈ Ioo a b, HasDerivAt f (p x) x)
    (hineq : ∀ x ∈ Ioo a b, 0 ≤ p x + c * f x)
    (ha : 0 ≤ f a) :
    ∀ t ∈ Icc a b, 0 ≤ f t := by
  have hd (x : ℝ) (hx : x ∈ Ioo a b) :
      HasDerivAt (fun x => Real.exp (c * x) * f x)
        (Real.exp (c * x) * (p x + c * f x)) x := by
    convert (((hasDerivAt_id x).const_mul c).exp.mul (hp x hx)) using 1
    · funext y; rfl
    · dsimp; ring
  have hm : MonotoneOn (fun x => Real.exp (c * x) * f x) (Icc a b) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hf)
      (f' := fun x => Real.exp (c * x) * (p x + c * f x))
    · intro x hx
      exact (hd x (by simpa only [interior_Icc] using hx)).hasDerivWithinAt
    · intro x hx
      exact mul_nonneg (Real.exp_pos _).le (hineq x (by simpa only [interior_Icc] using hx))
  intro t ht
  have hstart : 0 ≤ Real.exp (c * a) * f a := mul_nonneg (Real.exp_pos _).le ha
  have hbound := hm (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
  exact nonneg_of_mul_nonneg_right (hstart.trans hbound) (Real.exp_pos _)

/-- Actual second-order comparison with matched initial displacement and
nonnegative initial velocity. No sign of c or division by c is needed. -/
theorem cosh_lower_of_second_order
    {q p r : ℝ → ℝ} {a b c : ℝ}
    (hq : ContinuousOn q (Icc a b)) (hp : ContinuousOn p (Icc a b))
    (hqd : ∀ x ∈ Ioo a b, HasDerivAt q (p x) x)
    (hpd : ∀ x ∈ Ioo a b, HasDerivAt p (r x) x)
    (hineq : ∀ x ∈ Ioo a b, c ^ 2 * q x ≤ r x)
    (hpa : 0 ≤ p a) :
    ∀ t ∈ Icc a b, q a * Real.cosh (c * (t - a)) ≤ q t := by
  let y : ℝ → ℝ := fun x => q x - q a * Real.cosh (c * (x - a))
  let yp : ℝ → ℝ := fun x => p x - q a * c * Real.sinh (c * (x - a))
  let ypp : ℝ → ℝ := fun x => r x - q a * c ^ 2 * Real.cosh (c * (x - a))
  have hy : ContinuousOn y (Icc a b) :=
    hq.sub ((continuous_const.mul (Real.continuous_cosh.comp
      (continuous_const.mul (continuous_id.sub continuous_const)))).continuousOn)
  have hyp : ContinuousOn yp (Icc a b) :=
    hp.sub ((continuous_const.mul (Real.continuous_sinh.comp
      (continuous_const.mul (continuous_id.sub continuous_const)))).continuousOn)
  have hyd (x : ℝ) (hx : x ∈ Ioo a b) : HasDerivAt y (yp x) x := by
    convert (hqd x hx).sub
      (((((hasDerivAt_id x).sub_const a).const_mul c).cosh).const_mul (q a)) using 1
    · funext t; rfl
    · dsimp [yp]; ring
  have hypd (x : ℝ) (hx : x ∈ Ioo a b) : HasDerivAt yp (ypp x) x := by
    convert (hpd x hx).sub
      (((((hasDerivAt_id x).sub_const a).const_mul c).sinh).const_mul (q a * c)) using 1
    · funext t; rfl
    · dsimp [ypp]; ring
  have hz : ∀ t ∈ Icc a b, 0 ≤ yp t - c * y t := by
    apply nonneg_of_deriv_add_mul_nonneg
      (hyp.sub (continuousOn_const.mul hy))
      (fun x hx => (hypd x hx).sub ((hyd x hx).const_mul c))
      (c := c)
    · intro x hx
      dsimp [yp, y, ypp]
      nlinarith [hineq x hx]
    · simpa [yp, y] using hpa
  have hypos : ∀ t ∈ Icc a b, 0 ≤ y t := by
    apply nonneg_of_deriv_add_mul_nonneg hy hyd (c := -c)
    · intro x hx
      have ht := hz x ⟨hx.1.le, hx.2.le⟩
      linarith
    · simp [y]
  intro t ht
  have h := hypos t ht
  dsimp [y] at h
  linarith

/-- Signed differential upper bound integrated on the actual interval; no
absolute-value estimate on the derivative is assumed. -/
theorem exp_upper_of_deriv_le
    {f p : ℝ → ℝ} {a b c : ℝ}
    (hf : ContinuousOn f (Icc a b))
    (hp : ∀ x ∈ Ioo a b, HasDerivAt f (p x) x)
    (hineq : ∀ x ∈ Ioo a b, p x ≤ c * f x) :
    ∀ t ∈ Icc a b, f t ≤ f a * Real.exp (c * (t - a)) := by
  let y : ℝ → ℝ := fun x => f a * Real.exp (c * (x - a)) - f x
  let yp : ℝ → ℝ := fun x => f a * c * Real.exp (c * (x - a)) - p x
  have hy : ContinuousOn y (Icc a b) :=
    ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const)))).continuousOn).sub hf
  have hyd (x : ℝ) (hx : x ∈ Ioo a b) : HasDerivAt y (yp x) x := by
    convert (((((hasDerivAt_id x).sub_const a).const_mul c).exp).const_mul (f a)).sub
      (hp x hx) using 1
    · funext t; rfl
    · dsimp [yp]; ring
  have hypos : ∀ t ∈ Icc a b, 0 ≤ y t := by
    apply nonneg_of_deriv_add_mul_nonneg hy hyd (c := -c)
    · intro x hx
      dsimp [y, yp]
      nlinarith [hineq x hx]
    · simp [y]
  intro t ht
  have h := hypos t ht
  dsimp [y] at h
  linarith

/-- The physical positive-part conclusion uses the second-order inequality
only when beta is positive. Otherwise it uses the first derivative's sign. -/
theorem cosh_lower_with_positive_part
    {q p r : ℝ → ℝ} {a b R beta : ℝ}
    (hq : ContinuousOn q (Icc a b)) (hp : ContinuousOn p (Icc a b))
    (hqd : ∀ x ∈ Ioo a b, HasDerivAt q (p x) x)
    (hpd : ∀ x ∈ Ioo a b, HasDerivAt p (r x) x)
    (hineq : ∀ x ∈ Ioo a b, R ^ 2 * beta * q x ≤ r x)
    (hpn : ∀ x ∈ Icc a b, 0 ≤ p x) :
    ∀ t ∈ Icc a b,
      q a * Real.cosh (R * Real.sqrt (max beta 0) * (t - a)) ≤ q t := by
  intro t ht
  have ha : a ∈ Icc a b := left_mem_Icc.mpr (ht.1.trans ht.2)
  by_cases hb : 0 < beta
  · apply cosh_lower_of_second_order hq hp hqd hpd ?_ (hpn a ha) t ht
    intro x hx
    have hs : (R * Real.sqrt (max beta 0)) ^ 2 = R ^ 2 * beta := by
      rw [mul_pow, max_eq_left hb.le, Real.sq_sqrt hb.le]
    rw [hs]
    exact hineq x hx
  · have hm : MonotoneOn q (Icc a b) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hq (f' := p)
      · intro x hx
        exact (hqd x (by simpa only [interior_Icc] using hx)).hasDerivWithinAt
      · intro x hx
        have hx' : x ∈ Ioo a b := by simpa only [interior_Icc] using hx
        exact hpn x ⟨hx'.1.le, hx'.2.le⟩
    have hz : max beta 0 = 0 := max_eq_right (le_of_not_gt hb)
    simpa only [hz, Real.sqrt_zero, mul_zero, zero_mul, Real.cosh_zero, mul_one]
      using hm ha ht ht.1

end SWEExactMomentsR4.ScalarODE
