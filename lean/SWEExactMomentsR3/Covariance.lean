module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false
open MeasureTheory Filter
open scoped RealInnerProductSpace Topology
namespace SWEExactMomentsR3.Covariance
variable {A B H : Type*} [MeasurableSpace A] [MeasurableSpace B]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {μ : Measure A} {ν : Measure B} [SFinite μ] [SFinite ν]

/-- Row integrability and a row bound imply integrability of the weighted square,
without assuming integrability of any two-variable weighted expression. -/
theorem weighted_left
    (K : A × B → ℝ) (hK : StronglyMeasurable K)
    (w : A → ℝ) (hw : StronglyMeasurable w) (hwi : Integrable w μ)
    (hw0 : ∀ x, 0 ≤ w x) (C : ℝ)
    (hrowi : ∀ᵐ x ∂μ, Integrable (fun y => K (x,y)) ν)
    (hrow : ∀ᵐ x ∂μ, (∫ y, |K (x,y)| ∂ν) ≤ C) :
    Integrable (fun z => |K z| * w z.1) (μ.prod ν) ∧
    (∫ z, |K z| * w z.1 ∂μ.prod ν) ≤ C * ∫ x, w x ∂μ := by
  have hm : StronglyMeasurable (fun z : A × B => |K z| * w z.1) :=
    hK.norm.mul (hw.comp_measurable measurable_fst)
  have heq (x : A) : (∫ y, ‖|K (x,y)| * w x‖ ∂ν) =
      (∫ y, |K (x,y)| ∂ν) * w x := by
    simp_rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (hw0 x)]
    exact integral_mul_const _ _
  have hn : Integrable (fun x => ∫ y, ‖|K (x,y)| * w x‖ ∂ν) μ := by
    apply (hwi.const_mul C).mono' hm.norm.integral_prod_right'.aestronglyMeasurable
    filter_upwards [hrow] with x hx
    rw [heq, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (integral_nonneg fun y => abs_nonneg _) (hw0 x))]
    simpa [mul_comm] using mul_le_mul_of_nonneg_right hx (hw0 x)
  have hi : Integrable (fun z => |K z| * w z.1) (μ.prod ν) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).2
    refine ⟨?_, hn⟩
    filter_upwards [hrowi] with x hx
    exact hx.norm.mul_const (w x)
  refine ⟨hi, ?_⟩
  rw [integral_prod _ hi]
  simp_rw [integral_mul_const]
  rw [← integral_const_mul]
  apply integral_mono_ae
  · simpa only [heq] using hn
  · exact hwi.const_mul C
  filter_upwards [hrow] with x hx
  simpa [mul_comm] using mul_le_mul_of_nonneg_right hx (hw0 x)

/-- The signed Hilbert-valued Schur bound, with absolute integrability derived. -/
theorem schur_young
    (K : A × B → ℝ) (hK : StronglyMeasurable K)
    (C : ℝ)
    (hrowi : ∀ᵐ x ∂μ, Integrable (fun y => K (x,y)) ν)
    (hrow : ∀ᵐ x ∂μ, (∫ y, |K (x,y)| ∂ν) ≤ C)
    (hcoli : ∀ᵐ y ∂ν, Integrable (fun x => K (x,y)) μ)
    (hcol : ∀ᵐ y ∂ν, (∫ x, |K (x,y)| ∂μ) ≤ C)
    (f : A → H) (g : B → H)
    (hf : StronglyMeasurable f) (hg : StronglyMeasurable g)
    (hfi : Integrable (fun x => ‖f x‖ ^ 2) μ)
    (hgi : Integrable (fun y => ‖g y‖ ^ 2) ν) :
    Integrable (fun z => K z * inner ℝ (f z.1) (g z.2)) (μ.prod ν) ∧
    |∫ z, K z * inner ℝ (f z.1) (g z.2) ∂μ.prod ν| ≤
      C / 2 * ((∫ x, ‖f x‖ ^ 2 ∂μ) + ∫ y, ‖g y‖ ^ 2 ∂ν) := by
  obtain ⟨hLi,hLb⟩ := weighted_left K hK (fun x => ‖f x‖ ^ 2)
    (hf.norm.pow 2) hfi (fun x => sq_nonneg _) C hrowi hrow
  obtain ⟨hRi',hRb'⟩ := weighted_left (fun z : B × A => K z.swap)
    (hK.comp_measurable measurable_swap) (fun y => ‖g y‖ ^ 2)
    (hg.norm.pow 2) hgi (fun y => sq_nonneg _) C hcoli hcol
  have hRi : Integrable (fun z : A × B => |K z| * ‖g z.2‖ ^ 2) (μ.prod ν) :=
    hRi'.swap
  have hRb : (∫ z : A × B, |K z| * ‖g z.2‖ ^ 2 ∂μ.prod ν) ≤
      C * ∫ y, ‖g y‖ ^ 2 ∂ν := by
    rw [← integral_prod_swap (fun z : A × B => |K z| * ‖g z.2‖ ^ 2)]
    exact hRb'
  have henv := (hLi.add hRi).div_const 2
  have hpt (z : A × B) : ‖K z * inner ℝ (f z.1) (g z.2)‖ ≤
      (|K z| * ‖f z.1‖ ^ 2 + |K z| * ‖g z.2‖ ^ 2) / 2 := by
    rw [Real.norm_eq_abs, abs_mul]
    have hinner := abs_real_inner_le_norm (f z.1) (g z.2)
    have hsq := sq_nonneg (‖f z.1‖ - ‖g z.2‖)
    have hy : |inner ℝ (f z.1) (g z.2)| ≤ (‖f z.1‖ ^ 2 + ‖g z.2‖ ^ 2) / 2 := by
      nlinarith
    have := mul_le_mul_of_nonneg_left hy (abs_nonneg (K z))
    nlinarith
  have hi : Integrable (fun z => K z * inner ℝ (f z.1) (g z.2)) (μ.prod ν) := by
    apply henv.mono'
    · exact (hK.mul ((hf.comp_measurable measurable_fst).inner
        (hg.comp_measurable measurable_snd))).aestronglyMeasurable
    · exact ae_of_all _ hpt
  refine ⟨hi, ?_⟩
  have hb := norm_integral_le_of_norm_le henv (ae_of_all _ hpt)
  simp only [Pi.add_apply] at hb
  rw [Real.norm_eq_abs, integral_div, integral_add hLi hRi] at hb
  nlinarith

/-- Optimized full L2 bound, including zero-energy inputs. -/
theorem schur_bound
    (K : A × B → ℝ) (hK : StronglyMeasurable K)
    (C : ℝ) (hC : 0 ≤ C)
    (hrowi : ∀ᵐ x ∂μ, Integrable (fun y => K (x,y)) ν)
    (hrow : ∀ᵐ x ∂μ, (∫ y, |K (x,y)| ∂ν) ≤ C)
    (hcoli : ∀ᵐ y ∂ν, Integrable (fun x => K (x,y)) μ)
    (hcol : ∀ᵐ y ∂ν, (∫ x, |K (x,y)| ∂μ) ≤ C)
    (f : A → H) (g : B → H)
    (hf : StronglyMeasurable f) (hg : StronglyMeasurable g)
    (hfi : Integrable (fun x => ‖f x‖ ^ 2) μ)
    (hgi : Integrable (fun y => ‖g y‖ ^ 2) ν) :
    Integrable (fun z => K z * inner ℝ (f z.1) (g z.2)) (μ.prod ν) ∧
    |∫ z, K z * inner ℝ (f z.1) (g z.2) ∂μ.prod ν| ≤
      C * Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) * Real.sqrt (∫ y, ‖g y‖ ^ 2 ∂ν) := by
  have hi := (schur_young K hK C hrowi hrow hcoli hcol f g hf hg hfi hgi).1
  refine ⟨hi, ?_⟩
  let I : ℝ := ∫ z, K z * inner ℝ (f z.1) (g z.2) ∂μ.prod ν
  let F : ℝ := ∫ x, ‖f x‖ ^ 2 ∂μ
  let G : ℝ := ∫ y, ‖g y‖ ^ 2 ∂ν
  have hF : 0 ≤ F := integral_nonneg fun x => sq_nonneg _
  have hG : 0 ≤ G := integral_nonneg fun y => sq_nonneg _
  have hpoly (t : ℝ) : 0 ≤ (C * F) * (t * t) + (-2 * I) * t + C * G := by
    have hti : Integrable (fun x => ‖t • f x‖ ^ 2) μ := by
      simpa only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] using hfi.const_mul (t^2)
    have ht := (schur_young K hK C hrowi hrow hcoli hcol
      (fun x => t • f x) g (hf.const_smul t) hg hti hgi).2
    have heq : (∫ z, K z * inner ℝ (t • f z.1) (g z.2) ∂μ.prod ν) = t * I := by
      simp only [real_inner_smul_left]
      simp_rw [mul_left_comm (K _) t]
      exact integral_const_mul _ _
    have heqF : (∫ x, ‖t • f x‖ ^ 2 ∂μ) = t^2 * F := by
      simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      exact integral_const_mul _ _
    rw [heq, heqF] at ht
    have hlo := le_abs_self (t * I)
    change |t * I| ≤ C / 2 * (t^2 * F + G) at ht
    nlinarith
  have hd := discrim_le_zero hpoly
  dsimp [discrim] at hd
  have hsq : I^2 ≤ (C * Real.sqrt F * Real.sqrt G)^2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hF, Real.sq_sqrt hG]
    nlinarith [hd]
  have hpos : 0 ≤ C * Real.sqrt F * Real.sqrt G :=
    mul_nonneg (mul_nonneg hC (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have := (sq_le_sq₀ (abs_nonneg I) hpos).1 (by simpa only [sq_abs] using hsq)
  exact this

/-- Covariance quadratic forms are continuous under ordinary L2 approximation,
quantitatively, without pointwise nonnegativity of the kernel. -/
theorem square_difference_bound
    (K : A × A → ℝ) (hK : StronglyMeasurable K)
    (C : ℝ) (hC : 0 ≤ C)
    (hrowi : ∀ᵐ x ∂μ, Integrable (fun y => K (x,y)) μ)
    (hrow : ∀ᵐ x ∂μ, (∫ y, |K (x,y)| ∂μ) ≤ C)
    (hcoli : ∀ᵐ y ∂μ, Integrable (fun x => K (x,y)) μ)
    (hcol : ∀ᵐ y ∂μ, (∫ x, |K (x,y)| ∂μ) ≤ C)
    (f g : A → H) (hf : StronglyMeasurable f) (hg : StronglyMeasurable g)
    (hfi : Integrable (fun x => ‖f x‖ ^ 2) μ)
    (hgi : Integrable (fun y => ‖g y‖ ^ 2) μ) :
    |(∫ z, K z * inner ℝ (f z.1) (f z.2) ∂μ.prod μ) -
      ∫ z, K z * inner ℝ (g z.1) (g z.2) ∂μ.prod μ| ≤
      C * (∫ x, ‖f x - g x‖ ^ 2 ∂μ) +
      2 * C * Real.sqrt (∫ x, ‖f x - g x‖ ^ 2 ∂μ) *
        Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ) := by
  let d : A → H := fun x => f x - g x
  have hd : StronglyMeasurable d := hf.sub hg
  have hdi : Integrable (fun x => ‖d x‖^2) μ := by
    apply (memLp_two_iff_integrable_sq_norm hd.aestronglyMeasurable).1
    exact ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).2 hfi).sub
      ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).2 hgi)
  have hfB := schur_bound K hK C hC hrowi hrow hcoli hcol f f hf hf hfi hfi
  have hgB := schur_bound K hK C hC hrowi hrow hcoli hcol g g hg hg hgi hgi
  have hdd := schur_bound K hK C hC hrowi hrow hcoli hcol d d hd hd hdi hdi
  have hdg := schur_bound K hK C hC hrowi hrow hcoli hcol d g hd hg hdi hgi
  have hgd := schur_bound K hK C hC hrowi hrow hcoli hcol g d hg hd hgi hdi
  have heq : (∫ z, K z * inner ℝ (f z.1) (f z.2) ∂μ.prod μ) -
      (∫ z, K z * inner ℝ (g z.1) (g z.2) ∂μ.prod μ) =
      ((∫ z, K z * inner ℝ (d z.1) (d z.2) ∂μ.prod μ) +
       (∫ z, K z * inner ℝ (d z.1) (g z.2) ∂μ.prod μ)) +
       (∫ z, K z * inner ℝ (g z.1) (d z.2) ∂μ.prod μ) := by
    have hsum : Integrable (fun z => K z * inner ℝ (d z.1) (d z.2) +
        K z * inner ℝ (d z.1) (g z.2)) (μ.prod μ) := hdd.1.add hdg.1
    rw [← integral_sub hfB.1 hgB.1, ← integral_add hdd.1 hdg.1,
      ← integral_add hsum hgd.1]
    apply integral_congr_ae
    filter_upwards with z
    dsimp [d]
    simp only [inner_sub_left, inner_sub_right]
    ring
  rw [heq]
  have hab := abs_add_le
    ((∫ z, K z * inner ℝ (d z.1) (d z.2) ∂μ.prod μ) +
     (∫ z, K z * inner ℝ (d z.1) (g z.2) ∂μ.prod μ))
    (∫ z, K z * inner ℝ (g z.1) (d z.2) ∂μ.prod μ)
  have hab' := abs_add_le
    (∫ z, K z * inner ℝ (d z.1) (d z.2) ∂μ.prod μ)
    (∫ z, K z * inner ℝ (d z.1) (g z.2) ∂μ.prod μ)
  have hs := Real.sq_sqrt (integral_nonneg (μ := μ) (fun x => sq_nonneg ‖d x‖))
  have hdd' := hdd.2
  have hdg' := hdg.2
  have hgd' := hgd.2
  change _ ≤ C * (∫ x, ‖d x‖ ^ 2 ∂μ) +
    2 * C * Real.sqrt (∫ x, ‖d x‖ ^ 2 ∂μ) * Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ)
  nlinarith

theorem square_tendsto
    (K : A × A → ℝ) (hK : StronglyMeasurable K)
    (C : ℝ) (hC : 0 ≤ C)
    (hrowi : ∀ᵐ x ∂μ, Integrable (fun y => K (x,y)) μ)
    (hrow : ∀ᵐ x ∂μ, (∫ y, |K (x,y)| ∂μ) ≤ C)
    (hcoli : ∀ᵐ y ∂μ, Integrable (fun x => K (x,y)) μ)
    (hcol : ∀ᵐ y ∂μ, (∫ x, |K (x,y)| ∂μ) ≤ C)
    (fseq : ℕ → A → H) (f : A → H)
    (hseq : ∀ n, StronglyMeasurable (fseq n)) (hf : StronglyMeasurable f)
    (hseqi : ∀ n, Integrable (fun x => ‖fseq n x‖ ^ 2) μ)
    (hfi : Integrable (fun x => ‖f x‖ ^ 2) μ)
    (hconv : Tendsto (fun n => ∫ x, ‖fseq n x - f x‖ ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z, K z * inner ℝ (fseq n z.1) (fseq n z.2) ∂μ.prod μ)
      atTop (𝓝 (∫ z, K z * inner ℝ (f z.1) (f z.2) ∂μ.prod μ)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.2
  have hb := (hconv.const_mul C).add
    ((hconv.sqrt.const_mul (2*C)).mul_const (Real.sqrt (∫ x, ‖f x‖^2 ∂μ)))
  simp only [Real.sqrt_zero, mul_zero, zero_mul, add_zero] at hb
  apply squeeze_zero (fun n => norm_nonneg _) _ hb
  intro n
  simpa only [Real.norm_eq_abs] using
    square_difference_bound K hK C hC hrowi hrow hcoli hcol
      (fseq n) f (hseq n) hf (hseqi n) hfi

theorem square_nonneg_of_approx
    (K : A × A → ℝ) (hK : StronglyMeasurable K)
    (C : ℝ) (hC : 0 ≤ C)
    (hrowi : ∀ᵐ x ∂μ, Integrable (fun y => K (x,y)) μ)
    (hrow : ∀ᵐ x ∂μ, (∫ y, |K (x,y)| ∂μ) ≤ C)
    (hcoli : ∀ᵐ y ∂μ, Integrable (fun x => K (x,y)) μ)
    (hcol : ∀ᵐ y ∂μ, (∫ x, |K (x,y)| ∂μ) ≤ C)
    (fseq : ℕ → A → H) (f : A → H)
    (hseq : ∀ n, StronglyMeasurable (fseq n)) (hf : StronglyMeasurable f)
    (hseqi : ∀ n, Integrable (fun x => ‖fseq n x‖ ^ 2) μ)
    (hfi : Integrable (fun x => ‖f x‖ ^ 2) μ)
    (hconv : Tendsto (fun n => ∫ x, ‖fseq n x - f x‖ ^ 2 ∂μ) atTop (𝓝 0))
    (hpos : ∀ n, 0 ≤ ∫ z, K z * inner ℝ (fseq n z.1) (fseq n z.2) ∂μ.prod μ) :
    0 ≤ ∫ z, K z * inner ℝ (f z.1) (f z.2) ∂μ.prod μ := by
  exact ge_of_tendsto' (square_tendsto K hK C hC hrowi hrow hcoli hcol
    fseq f hseq hf hseqi hfi hconv) hpos

end SWEExactMomentsR3.Covariance
