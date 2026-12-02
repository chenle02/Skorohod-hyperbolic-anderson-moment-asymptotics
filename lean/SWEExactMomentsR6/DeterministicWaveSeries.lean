module

public import SWEExactMomentsR6.OrderedWaveMass
public import SWEExactMomentsR4.SpatialRayleigh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Tactic

/-!
Unqualified numbered references are to the deterministic wave note, arXiv:2611.38873v1.
-/

@[expose] public section
set_option autoImplicit false

open Filter MeasureTheory Set
open scoped BigOperators

namespace SWEColored

open SWER6Amplitude

/-- Evaluate a unit-time potential on the ambient coordinates, using zero
outside the time box. -/
noncomputable def extendUnitPotential (V : UnitTime → ℝ → ℝ) (q : ℝ × ℝ) : ℝ := by
  classical
  exact if ht : q.1 ∈ Icc (0 : ℝ) 1 then V ⟨q.1, ht⟩ q.2 else 0

theorem measurable_extendUnitPotential {V : UnitTime → ℝ → ℝ}
    (hV : Measurable (fun q : UnitTime × ℝ => V q.1 q.2)) : Measurable (extendUnitPotential V) := by
  let inc : UnitTime × ℝ → ℝ × ℝ := Prod.map Subtype.val id
  have hi : MeasurableEmbedding inc :=
    (MeasurableEmbedding.subtype_coe measurableSet_Icc).prodMap MeasurableEmbedding.id
  have he : extendUnitPotential V = Function.extend inc
      (fun q : UnitTime × ℝ => V q.1 q.2) (fun _ => 0) := by
    funext q
    unfold extendUnitPotential
    split
    · rename_i ht
      have hq : inc (⟨q.1, ht⟩, q.2) = q := rfl
      simpa only [hq] using
        (hi.injective.extend_apply (fun z => V z.1 z.2) (fun _ => 0) (⟨q.1, ht⟩, q.2)).symm
    · rename_i ht
      have hnone : ¬∃ a : UnitTime × ℝ, inc a = q := by
        rintro ⟨⟨s, y⟩, h⟩
        have htime : (s : ℝ) = q.1 := congrArg Prod.fst h
        exact ht (htime ▸ s.property)
      exact (Function.extend_apply' (fun z => V z.1 z.2) (fun _ => 0) q hnone).symm
  rw [he]
  exact hi.measurable_extend hV measurable_const

/-- Degree n of the Duhamel series, before its R^(2n) prefactor. -/
noncomputable def deterministicWaveCoefficient (R : ℝ) (V : UnitTime → ℝ → ℝ)
    (n : ℕ) (t : UnitTime) (x : ℝ) : ℝ :=
  ∫ points, orderedWaveKernel R points (t.val, x) *
    ∏ j : Fin n, extendUnitPotential V (points j) ∂orderedChainMeasure (Icc 0 1) n

/-- Each coefficient is a genuine integral. Its absolute value is bounded
by B^n times the ordered-kernel mass. -/
theorem deterministicWaveCoefficient_bound {R : ℝ} (hR : 0 < R)
    (V : UnitTime → ℝ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hV : Measurable (fun q : UnitTime × ℝ => V q.1 q.2))
    (hVB : ∀ t x, |V t x| ≤ B) (n : ℕ) (t : UnitTime) (x : ℝ) :
    Integrable (fun points => orderedWaveKernel R points (t.val, x) *
      ∏ j : Fin n, extendUnitPotential V (points j)) (orderedChainMeasure (Icc 0 1) n) ∧
    |deterministicWaveCoefficient R V n t x| ≤ B ^ n *
      (t.val ^ (2 * n) / ((2 * n).factorial : ℝ)) := by
  have ht : 0 ≤ t.val := t.property.1
  have hsub : Ioo 0 t.val ⊆ Icc (0 : ℝ) 1 :=
    fun _ hs => ⟨hs.1.le, hs.2.le.trans t.property.2⟩
  have hkernel := orderedWaveKernel_integrable hR n (t.val,x) ht hsub
  have hmeas : Measurable (fun points => orderedWaveKernel R points (t.val, x)) :=
    (measurable_orderedWaveKernel n R).comp (measurable_id.prodMk measurable_const)
  have hprod : Measurable (fun points : Fin n → ℝ × ℝ =>
      ∏ j : Fin n, extendUnitPotential V (points j)) :=
    Finset.measurable_prod _ fun j _ =>
      (measurable_extendUnitPotential hV).comp (measurable_pi_apply j)
  have hvbound (q : ℝ × ℝ) : |extendUnitPotential V q| ≤ B := by
    by_cases hq : q.1 ∈ Icc (0 : ℝ) 1
    · simpa only [extendUnitPotential, dite_eq_left hq] using hVB ⟨q.1,hq⟩ q.2
    · simpa only [extendUnitPotential, dite_eq_right hq, abs_zero] using hB
  have hdom (points : Fin n → ℝ × ℝ) :
      ‖orderedWaveKernel R points (t.val, x) * ∏ j : Fin n, extendUnitPotential V (points j)‖ ≤
        B ^ n * orderedWaveKernel R points (t.val, x) := by
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (orderedWaveKernel_nonneg hR _ _),
      Real.norm_eq_abs, Finset.abs_prod, mul_comm (B ^ n)]
    apply mul_le_mul_of_nonneg_left _ (orderedWaveKernel_nonneg hR _ _)
    calc
      _ ≤ ∏ _j : Fin n, B :=
        Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun _ _ => hvbound _)
      _ = B ^ n := Fin.prod_const _ _
  have hI := (hkernel.const_mul (B^n)).mono' (hmeas.mul hprod).aestronglyMeasurable
    (Filter.Eventually.of_forall hdom)
  refine ⟨hI, ?_⟩
  unfold deterministicWaveCoefficient
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans (by
    have hi := integral_mono hI.norm (hkernel.const_mul (B^n)) hdom
    rwa [integral_const_mul, orderedWaveKernel_integral hR n (t.val,x) ht hsub] at hi)

/-- The deterministic endpoint is the paper's Duhamel series, with its
constant initial term kept separate. -/
noncomputable def deterministicWaveEndpoint (R : ℝ) (V : UnitTime → ℝ → ℝ)
    (t : UnitTime) (x : ℝ) : ℝ :=
  1 + ∑' n : ℕ, R ^ (2 * (n+1)) * deterministicWaveCoefficient R V (n+1) t x

/-- The factorial bound on each positive-degree Duhamel term. -/
theorem deterministicWaveSeries_norm_le {R : ℝ} (hR : 0 < R)
    (V : UnitTime → ℝ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hV : Measurable (fun q : UnitTime × ℝ => V q.1 q.2))
    (hVB : ∀ t x, |V t x| ≤ B) (t : UnitTime) (x : ℝ) (n : ℕ) :
    ‖R ^ (2 * (n+1)) * deterministicWaveCoefficient R V (n+1) t x‖ ≤
      (R * Real.sqrt B * t.val) ^ (2 * (n+1)) / ((2 * (n+1)).factorial : ℝ) := by
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hR.le _), Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left
    (deterministicWaveCoefficient_bound hR V B hB hV hVB (n+1) t x).2
    (pow_nonneg hR.le _)).trans_eq ?_
  rw [mul_pow, mul_pow]
  have hroot : Real.sqrt B ^ (2 * (n+1)) = B ^ (n+1) := by
    rw [pow_mul, Real.sq_sqrt hB]
  rw [hroot]
  ring

/-- Absolute convergence of the Duhamel series for bounded measurable potentials. -/
theorem deterministicWaveSeries_summable {R : ℝ} (hR : 0 < R)
    (V : UnitTime → ℝ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hV : Measurable (fun q : UnitTime × ℝ => V q.1 q.2))
    (hVB : ∀ t x, |V t x| ≤ B) (t : UnitTime) (x : ℝ) :
    Summable (fun n : ℕ => ‖R ^ (2 * (n+1)) * deterministicWaveCoefficient R V (n+1) t x‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (deterministicWaveSeries_norm_le hR V B hB hV hVB t x)
    ((Real.hasSum_cosh (R * Real.sqrt B * t.val)).summable.comp_injective Nat.succ_injective)

/-- The Duhamel tail series converges uniformly on the full unit time and
space domain. The constant initial term is separate. -/
theorem deterministicWaveSeries_uniform {R : ℝ} (hR : 0 < R)
    (V : UnitTime → ℝ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hV : Measurable (fun q : UnitTime × ℝ => V q.1 q.2))
    (hVB : ∀ t x, |V t x| ≤ B) :
    TendstoUniformly
      (fun N (z : UnitTime × ℝ) => ∑ n ∈ Finset.range N,
        R ^ (2 * (n+1)) * deterministicWaveCoefficient R V (n+1) z.1 z.2)
      (fun z => ∑' n : ℕ, R ^ (2 * (n+1)) * deterministicWaveCoefficient R V (n+1) z.1 z.2)
      atTop := by
  have hs : Summable (fun n : ℕ => (R * Real.sqrt B) ^ (2 * (n+1)) /
      ((2 * (n+1)).factorial : ℝ)) :=
    (Real.hasSum_cosh (R * Real.sqrt B)).summable.comp_injective Nat.succ_injective
  refine tendstoUniformly_tsum_nat hs fun n z => ?_
  refine (deterministicWaveSeries_norm_le hR V B hB hV hVB z.1 z.2 n).trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply pow_le_pow_left₀ (by have := z.1.property.1; positivity)
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left z.1.property.2 (show 0 ≤ R * Real.sqrt B by positivity)

/-- For nonnegative potentials the constant initial term is a lower bound
for the deterministic endpoint. -/
theorem deterministicWaveEndpoint_one_le {R : ℝ} (hR : 0 < R)
    (V : UnitTime → ℝ → ℝ) (t : UnitTime) (x : ℝ) (hV0 : ∀ t x, 0 ≤ V t x) :
    1 ≤ deterministicWaveEndpoint R V t x := by
  unfold deterministicWaveEndpoint
  apply le_add_of_nonneg_right
  apply tsum_nonneg
  intro n
  apply mul_nonneg (pow_nonneg hR.le _)
  apply integral_nonneg
  intro points
  apply mul_nonneg (orderedWaveKernel_nonneg hR _ _)
  apply Finset.prod_nonneg
  intro j _
  unfold extendUnitPotential
  split
  · exact hV0 _ _
  · exact le_rfl

end SWEColored
