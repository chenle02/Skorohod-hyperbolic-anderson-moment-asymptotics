module
public import SWEExactMomentsR6.GaussianTilt
public import Mathlib.MeasureTheory.Function.LpSeminorm.Count
public import Mathlib.Tactic
public section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal
set_option autoImplicit false
namespace SWEGaussianTiltControls
open SWEGaussianTilt

-- Real imported definition-body consumer.
example (x : ℝ) (v : ℝ≥0) : tilt id v x = Real.exp (x-(v:ℝ)/2) := rfl

example : MemLp (tilt id 0) (ENNReal.ofReal (2:ℝ)) (gaussianReal 0 0) ∧
    lpNorm (tilt id 0) (ENNReal.ofReal (2:ℝ)) (gaussianReal 0 0) = 1 := by
  constructor
  · exact tilt_memLp (X:=id) HasLaw.id (by norm_num : (0:ℝ)<2)
  · simpa using tilt_lpNorm (X:=id) (v:=0) HasLaw.id (q:=2) (by norm_num)

example : lpNorm (tilt id 2) (ENNReal.ofReal (2:ℝ)) (gaussianReal 0 2) = Real.exp 1 := by
  convert tilt_lpNorm (X:=id) (v:=2) HasLaw.id (q:=2) (by norm_num) using 1
  congr 1
  change (1:ℝ) = (2-1)*2/2
  norm_num

/-- Nonzero mean with zero variance exposes the missing centering cost. -/
theorem wrong_mean_norm :
    lpNorm (tilt id 0) (ENNReal.ofReal (2:ℝ)) (gaussianReal 1 0) = Real.exp 1 := by
  simp [gaussianReal_zero_var, lpNorm, eLpNorm_dirac, tilt]

/-- Concrete signed observable, with negative mass and positive paired expectation. -/
theorem signed_observable_consumer :
    let μ : Measure ℝ := (1/2 : ℝ≥0∞) • Measure.dirac 0 + (1/2 : ℝ≥0∞) • Measure.dirac 1
    let U : ℝ → ℝ := fun x => if x=0 then -1 else 3
    U 0 < 0 ∧ (0:ℝ)<U 1 ∧
      Integrable (fun x => U x * tilt (fun _ : ℝ => 0) 0 x) μ ∧
      (1:ℝ) ≤ lpNorm U (ENNReal.ofReal (2:ℝ)) μ := by
  dsimp only
  let μ : Measure ℝ := (1/2 : ℝ≥0∞) • Measure.dirac 0 + (1/2 : ℝ≥0∞) • Measure.dirac 1
  let U : ℝ → ℝ := fun x => if x=0 then -1 else 3
  haveI : IsProbabilityMeasure μ := ⟨by simp only [μ, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]; simpa only [one_div] using ENNReal.inv_two_add_inv_two⟩
  have hUm : Measurable U :=
    Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const
  have hU : MemLp U (ENNReal.ofReal (2:ℝ)) μ :=
    MemLp.of_bound hUm.aestronglyMeasurable 3 (Eventually.of_forall (fun x => by
      dsimp [U]; split_ifs <;> norm_num))
  have hX : HasLaw (fun _ : ℝ => (0:ℝ)) (gaussianReal 0 0) μ := by
    refine ⟨measurable_const.aemeasurable, ?_⟩
    simp [Measure.map_const, gaussianReal_zero_var]
  have hiU : Integrable U μ := hU.integrable (by norm_num)
  have hp : (∫ x, U x * tilt (fun _ : ℝ => 0) 0 x ∂μ) = 1 := by
    simp only [tilt, NNReal.coe_zero, zero_div, sub_zero, Real.exp_zero, mul_one]
    change (∫ x, U x ∂((1/2 : ℝ≥0∞) • Measure.dirac 0 + (1/2 : ℝ≥0∞) • Measure.dirac 1)) = 1
    rw [integral_add_measure hiU.left_of_add_measure hiU.right_of_add_measure]
    norm_num [integral_smul_measure, U]
  have h := normalized_tilt_consumer (p:=2) (R:=1) (s:=0) (V:=1)
    (by norm_num) (by norm_num) (by norm_num) hX hU hp (by norm_num)
  refine ⟨by norm_num [U], by norm_num [U], h.2.2.1, ?_⟩
  simpa [U, μ] using h.2.2.2

end SWEGaussianTiltControls
