module
import SWEExactMoments
example : SWEExactMoments.quadraticMargin 0 0 = 0 := by
  norm_num [SWEExactMoments.quadraticMargin, SWEExactMoments.controlRadius]
