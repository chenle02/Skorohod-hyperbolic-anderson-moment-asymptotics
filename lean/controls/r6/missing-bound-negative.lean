module
import SWEExactMomentsR6.LimitControls
set_option autoImplicit false
open SWER6LimitControls
example : BddAbove (Set.range (fun x : ℝ => x)) := by
  simp only [iff_false_intro unbounded_objective]
