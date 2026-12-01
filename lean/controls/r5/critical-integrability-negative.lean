module
import SWEExactMomentsR5
open MeasureTheory
open scoped ENNReal
set_option autoImplicit false
example : Integrable (fun x : ℝ => Real.exp ((Real.sqrt (max x 0))^2)) (ProbabilityTheory.expMeasure 1) := by
  have hn : ¬ Integrable (fun x : ℝ => Real.exp ((Real.sqrt (max x 0))^2)) (ProbabilityTheory.expMeasure 1) := by
    simpa using SWER5.critical_radius_not_integrable (R:=1) (by norm_num)
  rw [iff_false_intro hn]
