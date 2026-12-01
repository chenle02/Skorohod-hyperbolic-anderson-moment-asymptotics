module
import SWEExactMomentsR6.LimitControls
set_option autoImplicit false
open Filter Topology SWER6Limits SWER6LimitControls
example : Tendsto (cutoffSup cutoffZero) atTop (𝓝 (objectiveSup globalBinary)) := by
  simp only [iff_false_intro missing_cofinal_limit_fails]
