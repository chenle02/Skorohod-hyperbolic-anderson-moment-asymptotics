module
import SWEExactMoments
example : 0 < SWEExactMoments.quadraticMargin 0 0 := by
  norm_num [SWEExactMoments.quadraticMargin, SWEExactMoments.controlRadius]
