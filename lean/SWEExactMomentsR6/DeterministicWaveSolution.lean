module

public import SWEExactMomentsR6.DeterministicWavePicard
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-!
Unqualified numbered references are to the deterministic wave note, arXiv:2611.38873v1.
-/

@[expose] public section
set_option autoImplicit false

open MeasureTheory Set Filter SWER6Amplitude
open scoped Topology

namespace SWEColored

/-- Product measure for a single vertex in the unit-time Duhamel integral. -/
noncomputable def waveDuhamelMeasure : Measure (ℝ × ℝ) :=
  ((volume : Measure ℝ).restrict (Icc 0 1)).prod volume

/-- The one-vertex backward cone kernel with its open time restriction. -/
noncomputable def waveDuhamelKernel (R : ℝ) (t : UnitTime) (x : ℝ) (q : ℝ × ℝ) : ℝ :=
  if q.1 ∈ Ioo 0 t.val then waveKernel R (t.val-q.1) (x-q.2) else 0

private theorem waveDuhamelKernel_eq_ordered (R : ℝ) (t : UnitTime) (x : ℝ) (q : ℝ × ℝ) :
    waveDuhamelKernel R t x q = orderedWaveKernel R (fun _ : Fin 1 => q) (t.val,x) := by
  have hi : (0 : Fin 1).succ = Fin.last 1 := by decide
  simp only [waveDuhamelKernel, orderedWaveKernel, Fin.forall_fin_one, Fin.prod_univ_one,
    hi, Fin.snoc_last, mem_Ioo]

private theorem measurable_waveDuhamelKernel (R : ℝ) (t : UnitTime) (x : ℝ) :
    Measurable (waveDuhamelKernel R t x) := by
  have h : Measurable (fun q : ℝ × ℝ => (((fun _ : Fin 1 => q), (t.val,x)) :
      (Fin 1 → ℝ × ℝ) × (ℝ × ℝ))) :=
    (measurable_pi_iff.2 fun _ => measurable_id).prodMk measurable_const
  rw [show waveDuhamelKernel R t x = _ from funext (waveDuhamelKernel_eq_ordered R t x)]
  exact (measurable_orderedWaveKernel 1 R).comp h

/-- The one-vertex kernel is Bochner integrable. -/
theorem waveDuhamelKernel_integrable {R : ℝ} (hR : 0 < R) (t : UnitTime) (x : ℝ) :
    Integrable (waveDuhamelKernel R t x) waveDuhamelMeasure := by
  let e := MeasurableEquiv.funUnique (Fin 1) (ℝ × ℝ)
  have hm : MeasurePreserving e (orderedChainMeasure (Icc 0 1) 1) waveDuhamelMeasure :=
    measurePreserving_funUnique waveDuhamelMeasure (Fin 1)
  have hsub : Ioo 0 t.val ⊆ Icc (0 : ℝ) 1 :=
    fun _ hy => ⟨hy.1.le, hy.2.le.trans t.property.2⟩
  have hi := orderedWaveKernel_integrable hR 1 (t.val,x) t.property.1 hsub
  let f (ps : Fin 1 → ℝ × ℝ) := orderedWaveKernel R ps (t.val,x)
  have he : waveDuhamelKernel R t x = f ∘ e.symm :=
    funext (waveDuhamelKernel_eq_ordered R t x)
  rw [he]
  exact ((hm.symm e).integrable_comp_emb e.symm.measurableEmbedding).2 hi

private theorem waveDuhamelKernel_nonneg {R : ℝ} (hR : 0 < R) (t : UnitTime) (x : ℝ)
    (q : ℝ × ℝ) : 0 ≤ waveDuhamelKernel R t x q := by
  rw [waveDuhamelKernel_eq_ordered]
  exact orderedWaveKernel_nonneg hR _ _

private theorem abs_extendUnitPotential_bounded
    {F : UnitTime → ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hFC : ∀ s y, |F s y| ≤ C)
    (q : ℝ × ℝ) : |extendUnitPotential F q| ≤ C := by
  by_cases hq : q.1 ∈ Icc (0 : ℝ) 1
  · simpa only [extendUnitPotential, dite_eq_left hq] using hFC ⟨q.1,hq⟩ q.2
  · simpa only [extendUnitPotential, dite_eq_right hq, abs_zero] using hC

/-- The integrand in a Duhamel step with a bounded measurable free
function is Bochner integrable. -/
theorem waveDuhamelStep_integrable {R : ℝ} (hR : 0 < R)
    {V F : UnitTime → ℝ → ℝ} {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hV : Measurable (fun q : UnitTime × ℝ => V q.1 q.2))
    (hF : Measurable (fun q : UnitTime × ℝ => F q.1 q.2))
    (hVB : ∀ s y, |V s y| ≤ B) (hFC : ∀ s y, |F s y| ≤ C)
    (t : UnitTime) (x : ℝ) :
    Integrable (fun q => waveDuhamelKernel R t x q * extendUnitPotential V q *
      extendUnitPotential F q) waveDuhamelMeasure := by
  have hm := ((measurable_waveDuhamelKernel R t x).mul
    (measurable_extendUnitPotential hV)).mul (measurable_extendUnitPotential hF)
  refine ((waveDuhamelKernel_integrable hR t x).mul_const (B*C)).mono'
    hm.aestronglyMeasurable (Filter.Eventually.of_forall fun q => ?_)
  have hk := waveDuhamelKernel_nonneg hR t x q
  simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg hk, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (abs_extendUnitPotential_bounded hB hVB q)
      (abs_extendUnitPotential_bounded hC hFC q) (abs_nonneg _) hB) hk

/-- The guarded integrand in the definition of the existing Duhamel
step is integrable for bounded measurable real data. -/
theorem waveDuhamelStep_guarded_integrable {R : ℝ} (hR : 0 < R)
    {V F : UnitTime → ℝ → ℝ} {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hV : Measurable (fun q : UnitTime × ℝ => V q.1 q.2))
    (hF : Measurable (fun q : UnitTime × ℝ => F q.1 q.2))
    (hVB : ∀ s y, |V s y| ≤ B) (hFC : ∀ s y, |F s y| ≤ C)
    (t : UnitTime) (x : ℝ) :
    Integrable (fun q : ℝ × ℝ => if q.1 ∈ Ioo 0 t.val then
        waveKernel R (t.val-q.1) (x-q.2) * extendUnitPotential V q * extendUnitPotential F q else 0)
      waveDuhamelMeasure := by
  apply (waveDuhamelStep_integrable hR hB hC hV hF hVB hFC t x).congr
  filter_upwards with q
  by_cases hq : q.1 ∈ Ioo 0 t.val
  · simp only [waveDuhamelKernel, ite_eq_left hq]
  · simp only [waveDuhamelKernel, ite_eq_right hq, zero_mul]

/-- The existing Duhamel operator expressed using its one-vertex kernel. -/
theorem waveDuhamelStep_eq_integral_kernel (R : ℝ) (V F : UnitTime → ℝ → ℝ)
    (t : UnitTime) (x : ℝ) :
    waveDuhamelStep R V F t x =
      ∫ q, waveDuhamelKernel R t x q * extendUnitPotential V q *
        extendUnitPotential F q ∂waveDuhamelMeasure := by
  apply integral_congr_ae
  filter_upwards with q
  by_cases hq : q.1 ∈ Ioo 0 t.val
  · simp only [waveDuhamelKernel, ite_eq_left hq]
  · simp only [waveDuhamelKernel, ite_eq_right hq, zero_mul]

/-- The full Picard series for bounded real initial data. -/
noncomputable def freeWaveSolution (R : ℝ) (V F : UnitTime → ℝ → ℝ)
    (t : UnitTime) (x : ℝ) : ℝ :=
  ∑' n : ℕ, R ^ (2*n) * freeWaveCoefficient R V F n t x

private noncomputable def freeWaveMajorant (R B C : ℝ) (n : ℕ) : ℝ :=
  C * ((R * Real.sqrt B)^(2*n) / ((2*n).factorial : ℝ))

private theorem summable_freeWaveMajorant (R B C : ℝ) :
    Summable (freeWaveMajorant R B C) := by
  change Summable (fun n : ℕ => C * ((R * Real.sqrt B)^(2*n) / ((2*n).factorial : ℝ)))
  exact (Real.hasSum_cosh (R * Real.sqrt B)).summable.mul_left C

private theorem freeWaveTerm_norm_le {R : ℝ} (hR : 0 < R)
    {V F : UnitTime → ℝ → ℝ} {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hV : Measurable (fun q : UnitTime × ℝ => V q.1 q.2))
    (hF : Measurable (fun q : UnitTime × ℝ => F q.1 q.2))
    (hb : ∀ s y, |V s y| ≤ B) (hc : ∀ s y, |F s y| ≤ C)
    (n : ℕ) (t : UnitTime) (x : ℝ) :
    ‖R ^ (2*n) * freeWaveCoefficient R V F n t x‖ ≤ freeWaveMajorant R B C n := by
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hR.le _), Real.norm_eq_abs]
  have hh := (freeWaveCoefficient_bound hR V F hB hC hV hF hb hc n t x).2
  refine (mul_le_mul_of_nonneg_left hh (pow_nonneg hR.le _)).trans ?_
  have ht : t.val^(2*n) ≤ 1 :=
    (pow_le_pow_left₀ t.property.1 t.property.2 _).trans_eq (one_pow _)
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ht (by positivity))
      (mul_nonneg hC (pow_nonneg hB _))) (pow_nonneg hR.le _)).trans_eq ?_
  unfold freeWaveMajorant
  rw [mul_pow, pow_mul (Real.sqrt B), Real.sq_sqrt hB]
  ring

private theorem freeWaveTerm_summable_norm {R : ℝ} (hR : 0 < R)
    {V F : UnitTime → ℝ → ℝ} {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hV : Measurable (fun q : UnitTime × ℝ => V q.1 q.2))
    (hF : Measurable (fun q : UnitTime × ℝ => F q.1 q.2))
    (hb : ∀ s y, |V s y| ≤ B) (hc : ∀ s y, |F s y| ≤ C)
    (t : UnitTime) (x : ℝ) :
    Summable (fun n : ℕ => ‖R ^ (2*n) * freeWaveCoefficient R V F n t x‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => freeWaveTerm_norm_le hR hB hC hV hF hb hc n t x)
    (summable_freeWaveMajorant R B C)

/-- The real Picard series is jointly measurable. -/
theorem measurable_freeWaveSolution (R : ℝ) {V F : UnitTime → ℝ → ℝ}
    (hV : Measurable (fun q : UnitTime × ℝ => V q.1 q.2))
    (hF : Measurable (fun q : UnitTime × ℝ => F q.1 q.2)) :
    Measurable (fun q : UnitTime × ℝ => freeWaveSolution R V F q.1 q.2) := by
  unfold freeWaveSolution
  apply Measurable.tsum
  intro n
  exact (measurable_freeWaveCoefficient n R hV hF).const_mul _

/-- The Picard series is uniformly bounded on the full observation domain. -/
theorem freeWaveSolution_norm_le {R : ℝ} (hR : 0 < R)
    {V F : UnitTime → ℝ → ℝ} {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hV : Measurable (fun q : UnitTime × ℝ => V q.1 q.2))
    (hF : Measurable (fun q : UnitTime × ℝ => F q.1 q.2))
    (hb : ∀ s y, |V s y| ≤ B) (hc : ∀ s y, |F s y| ≤ C)
    (t : UnitTime) (x : ℝ) :
    ‖freeWaveSolution R V F t x‖ ≤ C * Real.cosh (R * Real.sqrt B) := by
  let f (n : ℕ) := R ^ (2*n) * freeWaveCoefficient R V F n t x
  have hs : Summable (fun n => ‖f n‖) := freeWaveTerm_summable_norm hR hB hC hV hF hb hc t x
  change ‖∑' n, f n‖ ≤ _
  calc
    _ ≤ ∑' n, ‖f n‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' n, freeWaveMajorant R B C n :=
      hs.tsum_le_tsum (fun n => freeWaveTerm_norm_le hR hB hC hV hF hb hc n t x)
        (summable_freeWaveMajorant R B C)
    _ = _ := by
      have h := ((Real.hasSum_cosh (R * Real.sqrt B)).mul_left C).tsum_eq
      simpa only [freeWaveMajorant] using h

private theorem hasSum_extendUnitPotential {u : ℕ → UnitTime → ℝ → ℝ}
    {U : UnitTime → ℝ → ℝ} (h : ∀ t x, HasSum (fun n => u n t x) (U t x))
    (q : ℝ × ℝ) :
    HasSum (fun n => extendUnitPotential (u n) q) (extendUnitPotential U q) := by
  by_cases hq : q.1 ∈ Icc (0 : ℝ) 1
  · simpa only [extendUnitPotential, dite_eq_left hq] using h ⟨q.1,hq⟩ q.2
  · simp only [extendUnitPotential, dite_eq_right hq]
    exact hasSum_zero

private theorem extendUnitPotential_const_mul (c : ℝ) (F : UnitTime → ℝ → ℝ) (q : ℝ × ℝ) :
    extendUnitPotential (fun t x => c * F t x) q = c * extendUnitPotential F q := by
  simp only [extendUnitPotential]
  split <;> simp

private theorem waveDuhamelStep_const_mul (R c : ℝ) (V F : UnitTime → ℝ → ℝ)
    (t : UnitTime) (x : ℝ) :
    waveDuhamelStep R V (fun s y => c * F s y) t x =
      c * waveDuhamelStep R V F t x := by
  rw [waveDuhamelStep_eq_integral_kernel, waveDuhamelStep_eq_integral_kernel, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with q
  rw [extendUnitPotential_const_mul]
  ring

private theorem waveDuhamelStep_sub {R : ℝ} (hR : 0 < R)
    {V U W : UnitTime → ℝ → ℝ} {B C D : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hV : Measurable (fun q : UnitTime × ℝ => V q.1 q.2))
    (hU : Measurable (fun q : UnitTime × ℝ => U q.1 q.2))
    (hW : Measurable (fun q : UnitTime × ℝ => W q.1 q.2))
    (hb : ∀ s y, |V s y| ≤ B) (hc : ∀ s y, |U s y| ≤ C) (hd : ∀ s y, |W s y| ≤ D)
    (t : UnitTime) (x : ℝ) :
    waveDuhamelStep R V (fun s y => U s y - W s y) t x =
      waveDuhamelStep R V U t x - waveDuhamelStep R V W t x := by
  simp only [waveDuhamelStep_eq_integral_kernel,
    ← integral_sub (waveDuhamelStep_integrable hR hB hC hV hU hb hc t x)
      (waveDuhamelStep_integrable hR hB hD hV hW hb hd t x)]
  apply integral_congr_ae
  filter_upwards with q
  simp only [extendUnitPotential]
  split
  · ring
  · simp

private theorem waveDuhamelStep_freeWaveSolution_eq_tsum {R : ℝ} (hR : 0 < R)
    {V F : UnitTime → ℝ → ℝ} {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hV : Measurable (fun q : UnitTime × ℝ => V q.1 q.2))
    (hF : Measurable (fun q : UnitTime × ℝ => F q.1 q.2))
    (hb : ∀ s y, |V s y| ≤ B) (hc : ∀ s y, |F s y| ≤ C)
    (t : UnitTime) (x : ℝ) :
    waveDuhamelStep R V (freeWaveSolution R V F) t x =
      ∑' n : ℕ, R^(2*n) * freeWaveCoefficient R V F (n+1) t x := by
  let f (n : ℕ) (s : UnitTime) (y : ℝ) := R^(2*n) * freeWaveCoefficient R V F n s y
  let k (q : ℝ × ℝ) := waveDuhamelKernel R t x q * extendUnitPotential V q
  let g (n : ℕ) (q : ℝ × ℝ) := k q * extendUnitPotential (f n) q
  let A := freeWaveMajorant R B C
  let bound (n : ℕ) (q : ℝ × ℝ) := ‖k q‖ * A n
  have hA : Summable A := summable_freeWaveMajorant R B C
  have hkM : Measurable k := (measurable_waveDuhamelKernel R t x).mul (measurable_extendUnitPotential hV)
  have hkI : Integrable k waveDuhamelMeasure := by
    refine ((waveDuhamelKernel_integrable hR t x).mul_const B).mono' hkM.aestronglyMeasurable
      (Filter.Eventually.of_forall fun q => ?_)
    have hk := waveDuhamelKernel_nonneg hR t x q
    simp only [k, norm_mul, Real.norm_eq_abs, abs_of_nonneg hk]
    exact mul_le_mul_of_nonneg_left (abs_extendUnitPotential_bounded hB hb q) hk
  have hgM (n : ℕ) : AEStronglyMeasurable (g n) waveDuhamelMeasure :=
    (hkM.mul (measurable_extendUnitPotential
      ((measurable_freeWaveCoefficient n R hV hF).const_mul _))).aestronglyMeasurable
  have hbound (n : ℕ) : ∀ᵐ q ∂waveDuhamelMeasure, ‖g n q‖ ≤ bound n q := by
    refine Filter.Eventually.of_forall fun q => ?_
    change ‖k q * extendUnitPotential (f n) q‖ ≤ ‖k q‖ * A n
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have hpos : 0 ≤ A n := by
      unfold A freeWaveMajorant
      positivity
    simp only [Real.norm_eq_abs]
    exact abs_extendUnitPotential_bounded hpos
      (fun s y => freeWaveTerm_norm_le hR hB hC hV hF hb hc n s y) q
  have hsum : ∀ᵐ q ∂waveDuhamelMeasure, Summable (fun n => bound n q) :=
    Filter.Eventually.of_forall fun q => hA.mul_left ‖k q‖
  have hboundI : Integrable (fun q => ∑' n, bound n q) waveDuhamelMeasure := by
    have hEq : (fun q => ∑' n, bound n q) = fun q => ‖k q‖ * (∑' n, A n) := by
      funext q
      exact tsum_mul_left
    rw [hEq]
    exact hkI.norm.mul_const _
  have hf (s : UnitTime) (y : ℝ) : HasSum (fun n => f n s y) (freeWaveSolution R V F s y) :=
    (freeWaveTerm_summable_norm hR hB hC hV hF hb hc s y).of_norm.hasSum
  have hlim : ∀ᵐ q ∂waveDuhamelMeasure,
      HasSum (fun n => g n q) (k q * extendUnitPotential (freeWaveSolution R V F) q) :=
    Filter.Eventually.of_forall fun q => (hasSum_extendUnitPotential hf q).mul_left _
  have h := hasSum_integral_of_dominated_convergence bound hgM hbound hsum hboundI hlim
  rw [waveDuhamelStep_eq_integral_kernel, ← h.tsum_eq]
  apply tsum_congr
  intro n
  have hG : (∫ q, g n q ∂waveDuhamelMeasure) = waveDuhamelStep R V (f n) t x :=
    (waveDuhamelStep_eq_integral_kernel R V (f n) t x).symm
  rw [hG, show waveDuhamelStep R V (f n) t x =
    R^(2*n) * waveDuhamelStep R V (freeWaveCoefficient R V F n) t x from
      waveDuhamelStep_const_mul R _ V _ t x]
  rw [freeWaveCoefficient_succ hR V F hB hC hV hF hb hc]

/-- The full Picard series satisfies the real Duhamel fixed-point equation
(1.2), with the free term corresponding to the data in (3.2). -/
theorem freeWaveSolution_fixedPoint {R : ℝ} (hR : 0 < R)
    {V F : UnitTime → ℝ → ℝ} {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hV : Measurable (fun q : UnitTime × ℝ => V q.1 q.2))
    (hF : Measurable (fun q : UnitTime × ℝ => F q.1 q.2))
    (hb : ∀ s y, |V s y| ≤ B) (hc : ∀ s y, |F s y| ≤ C)
    (t : UnitTime) (x : ℝ) :
    freeWaveSolution R V F t x = F t x + R^2 * waveDuhamelStep R V (freeWaveSolution R V F) t x := by
  let f (n : ℕ) := R ^ (2*n) * freeWaveCoefficient R V F n t x
  have hf : HasSum f (freeWaveSolution R V F t x) :=
    (freeWaveTerm_summable_norm hR hB hC hV hF hb hc t x).of_norm.hasSum
  have hShift : HasSum (fun n : ℕ => f (n+1))
      (freeWaveSolution R V F t x - ∑ n ∈ Finset.range 1, f n) :=
    (hasSum_nat_add_iff' 1).mpr hf
  have h0 : (∑ n ∈ Finset.range 1, f n) = F t x := by simp [f, freeWaveCoefficient_zero]
  have hh : (∑' n, f (n+1)) = freeWaveSolution R V F t x - F t x := by
    rw [hShift.tsum_eq, h0]
  rw [waveDuhamelStep_freeWaveSolution_eq_tsum hR hB hC hV hF hb hc, ← tsum_mul_left]
  have he (n : ℕ) : R ^ 2 * (R ^ (2*n) * freeWaveCoefficient R V F (n+1) t x) = f (n+1) := by
    unfold f
    rw [← mul_assoc, ← pow_add, Nat.mul_add, mul_one, add_comm 2]
  simp_rw [he]
  rw [hh]
  ring

/-- Any two bounded measurable real fixed points with the same free term
coincide. Iterating the homogeneous difference gives the factorial decay. -/
theorem waveDuhamelFixedPoint_unique {R : ℝ} (hR : 0 < R)
    {V F U W : UnitTime → ℝ → ℝ} {B C D : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hV : Measurable (fun q : UnitTime × ℝ => V q.1 q.2))
    (hU : Measurable (fun q : UnitTime × ℝ => U q.1 q.2))
    (hW : Measurable (fun q : UnitTime × ℝ => W q.1 q.2))
    (hb : ∀ s y, |V s y| ≤ B) (hc : ∀ s y, |U s y| ≤ C) (hd : ∀ s y, |W s y| ≤ D)
    (hUeq : ∀ t x, U t x = F t x + R^2 * waveDuhamelStep R V U t x)
    (hWeq : ∀ t x, W t x = F t x + R^2 * waveDuhamelStep R V W t x) :
    U = W := by
  let H (t : UnitTime) (x : ℝ) := U t x - W t x
  have hM : Measurable (fun q : UnitTime × ℝ => H q.1 q.2) := hU.sub hW
  have hbd (t : UnitTime) (x : ℝ) : |H t x| ≤ C+D :=
    calc
      |H t x| = |U t x + -W t x| := by simp [H, sub_eq_add_neg]
      _ ≤ |U t x| + |W t x| := by simpa only [abs_neg] using abs_add_le (U t x) (-W t x)
      _ ≤ C+D := add_le_add (hc t x) (hd t x)
  have hH (t : UnitTime) (x : ℝ) : H t x = R^2 * waveDuhamelStep R V H t x := by
    have he : waveDuhamelStep R V H t x =
        waveDuhamelStep R V U t x - waveDuhamelStep R V W t x :=
      waveDuhamelStep_sub hR hB hC hD hV hU hW hb hc hd t x
    rw [he]
    dsimp only [H]
    linarith [hUeq t x, hWeq t x]
  have hstep (n : ℕ) : H = fun t x => R^(2*n) * freeWaveCoefficient R V H n t x := by
    induction n with
    | zero =>
      funext t x
      simp [freeWaveCoefficient_zero]
    | succ n ih =>
      funext t x
      calc
        _ = R^2 * waveDuhamelStep R V H t x := hH t x
        _ = R^2 * (R^(2*n) * waveDuhamelStep R V (freeWaveCoefficient R V H n) t x) := by
          nth_rw 1 [ih]
          rw [waveDuhamelStep_const_mul]
        _ = _ := by
          rw [← freeWaveCoefficient_succ hR V H hB (add_nonneg hC hD) hV hM hb hbd,
            ← mul_assoc, ← pow_add, Nat.mul_add, mul_one, add_comm 2]
  funext t x
  have hDecay :
      Tendsto (fun n : ℕ => R^(2*n) * freeWaveCoefficient R V H n t x) atTop (𝓝 0) :=
    (freeWaveTerm_summable_norm hR hB (add_nonneg hC hD) hV hM hb hbd t x).of_norm.tendsto_atTop_zero
  have he : (fun n : ℕ => R^(2*n) * freeWaveCoefficient R V H n t x) = fun _ => H t x := by
    funext n
    exact (congrFun (congrFun (hstep n) t) x).symm
  rw [he] at hDecay
  have h0 : H t x = 0 := tendsto_nhds_unique tendsto_const_nhds hDecay
  exact sub_eq_zero.mp h0

/-- The initial-displacement term in (3.2) for zero initial velocity. -/
noncomputable def wavePositionFreeTerm (R : ℝ) (χ : ℝ → ℝ) (t : UnitTime) (x : ℝ) : ℝ :=
  (χ (x+R*t.val) + χ (x-R*t.val)) / 2

/-- A bounded measurable profile gives the bounded measurable free term
used in the Picard construction, including a compact cutoff profile. -/
theorem wavePositionFreeTerm_measurable_bounded (R : ℝ) {χ : ℝ → ℝ} {C : ℝ}
    (hχ : Measurable χ) (hC : ∀ y, |χ y| ≤ C) :
    Measurable (fun q : UnitTime × ℝ => wavePositionFreeTerm R χ q.1 q.2) ∧
      ∀ t x, |wavePositionFreeTerm R χ t x| ≤ C := by
  have ht : Measurable (fun q : UnitTime × ℝ => R * q.1.val) :=
    measurable_const.mul (continuous_subtype_val.measurable.comp measurable_fst)
  refine ⟨((hχ.comp (measurable_snd.add ht)).add (hχ.comp (measurable_snd.sub ht))).div_const _, ?_⟩
  intro t x
  rw [wavePositionFreeTerm, abs_div, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), div_le_iff₀ two_pos]
  exact (abs_add_le _ _).trans (by linarith [hC (x+R*t.val), hC (x-R*t.val)])

/-- The Picard solution with displaced initial profile χ and zero
initial velocity satisfies the localized-data equation (3.2). -/
theorem wavePositionSolution_fixedPoint {R : ℝ} (hR : 0 < R)
    {V : UnitTime → ℝ → ℝ} {χ : ℝ → ℝ} {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hV : Measurable (fun q : UnitTime × ℝ => V q.1 q.2)) (hχ : Measurable χ)
    (hVB : ∀ s y, |V s y| ≤ B) (hχC : ∀ y, |χ y| ≤ C)
    (t : UnitTime) (x : ℝ) :
    freeWaveSolution R V (wavePositionFreeTerm R χ) t x =
      wavePositionFreeTerm R χ t x +
        R^2 * waveDuhamelStep R V (freeWaveSolution R V (wavePositionFreeTerm R χ)) t x := by
  obtain ⟨hF, hFC⟩ := wavePositionFreeTerm_measurable_bounded R hχ hχC
  exact freeWaveSolution_fixedPoint hR hB hC hV hF hVB hFC t x

/-- The existing unit-data endpoint is the bounded free-data solution
with the constant free term one. -/
theorem deterministicWaveEndpoint_eq_freeWaveSolution_one {R : ℝ} (hR : 0 < R)
    {V : UnitTime → ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hV : Measurable (fun q : UnitTime × ℝ => V q.1 q.2))
    (hb : ∀ s y, |V s y| ≤ B) (t : UnitTime) (x : ℝ) :
    deterministicWaveEndpoint R V t x = freeWaveSolution R V (fun _ _ => 1) t x := by
  let F : UnitTime → ℝ → ℝ := fun _ _ => 1
  let f (n : ℕ) := R^(2*n) * freeWaveCoefficient R V F n t x
  have hf : HasSum f (freeWaveSolution R V F t x) :=
    (freeWaveTerm_summable_norm hR hB zero_le_one hV measurable_const hb (by norm_num) t x).of_norm.hasSum
  have hShift : HasSum (fun n : ℕ => f (n+1))
      (freeWaveSolution R V F t x - ∑ n ∈ Finset.range 1, f n) :=
    (hasSum_nat_add_iff' 1).mpr hf
  have h0 : (∑ n ∈ Finset.range 1, f n) = 1 := by
    simp [f, F, freeWaveCoefficient_zero]
  unfold deterministicWaveEndpoint
  simp_rw [deterministicWaveCoefficient_eq_free_one hR]
  change 1 + (∑' n, f (n+1)) = _
  rw [hShift.tsum_eq, h0]
  ring

/-- The real unit-data endpoint solves (1.2) with an actual integral. -/
theorem deterministicWaveEndpoint_fixedPoint {R : ℝ} (hR : 0 < R)
    {V : UnitTime → ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hV : Measurable (fun q : UnitTime × ℝ => V q.1 q.2))
    (hb : ∀ s y, |V s y| ≤ B) (t : UnitTime) (x : ℝ) :
    deterministicWaveEndpoint R V t x =
      1 + R^2 * waveDuhamelStep R V (deterministicWaveEndpoint R V) t x := by
  have he : deterministicWaveEndpoint R V = freeWaveSolution R V (fun _ _ => 1) :=
    funext fun s => funext fun y => deterministicWaveEndpoint_eq_freeWaveSolution_one hR hB hV hb s y
  rw [he]
  exact freeWaveSolution_fixedPoint hR hB zero_le_one hV measurable_const hb (by norm_num) t x

/-- Lemma 2.2 and (2.4): a bounded measurable real solution of the
unit-data equation is the Picard endpoint and obeys the cosh bound. -/
theorem unitDataWaveSolution_eq_endpoint_and_bounds {R : ℝ} (hR : 0 < R)
    {V U : UnitTime → ℝ → ℝ} {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hV : Measurable (fun q : UnitTime × ℝ => V q.1 q.2))
    (hU : Measurable (fun q : UnitTime × ℝ => U q.1 q.2))
    (hV0 : ∀ s y, 0 ≤ V s y) (hVB : ∀ s y, V s y ≤ B)
    (hc : ∀ s y, |U s y| ≤ C)
    (heq : ∀ t x, U t x = 1 + R^2 * waveDuhamelStep R V U t x) :
    U = deterministicWaveEndpoint R V ∧
      ∀ t x, 1 ≤ U t x ∧ U t x ≤ Real.cosh (R * Real.sqrt B * t.val) := by
  have hb (s : UnitTime) (y : ℝ) : |V s y| ≤ B := by
    simpa only [abs_of_nonneg (hV0 s y)] using hVB s y
  let F : UnitTime → ℝ → ℝ := fun _ _ => 1
  let W := freeWaveSolution R V F
  have hF : Measurable (fun q : UnitTime × ℝ => F q.1 q.2) := measurable_const
  have hF1 (s : UnitTime) (y : ℝ) : |F s y| ≤ 1 := by simp [F]
  have hW : Measurable (fun q : UnitTime × ℝ => W q.1 q.2) :=
    measurable_freeWaveSolution R hV hF
  have hWb (t : UnitTime) (x : ℝ) : |W t x| ≤ Real.cosh (R * Real.sqrt B) := by
    have h := freeWaveSolution_norm_le hR hB zero_le_one hV hF hb hF1 t x
    simpa only [Real.norm_eq_abs, one_mul] using h
  have hWeq (t : UnitTime) (x : ℝ) :
      W t x = F t x + R^2 * waveDuhamelStep R V W t x :=
    freeWaveSolution_fixedPoint hR hB zero_le_one hV hF hb hF1 t x
  have hw := waveDuhamelFixedPoint_unique hR hB hC (Real.cosh_pos _).le
    hV hU hW hb hc hWb heq hWeq
  have hUe : U = deterministicWaveEndpoint R V :=
    hw.trans (funext fun t => funext fun x =>
      (deterministicWaveEndpoint_eq_freeWaveSolution_one hR hB hV hb t x).symm)
  refine ⟨hUe, ?_⟩
  rw [hUe]
  exact deterministicWaveEndpoint_le_cosh hR V hB hV hV0 hVB

end SWEColored
