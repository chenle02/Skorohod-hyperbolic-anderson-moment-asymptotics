module
import SWEExactMomentsR6.CutoffTransferControls
set_option autoImplicit false
open Filter Topology SWER6Limits SWER6CutoffControls
example : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 (objectiveSup zeroObjective)) := by
  simp only [iff_false_intro missing_error_decay_limit_fails]
