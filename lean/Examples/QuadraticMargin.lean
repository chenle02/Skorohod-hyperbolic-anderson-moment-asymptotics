module

import SWEExactMoments.QuadraticMargin

/-! A downstream use of the deterministic scalar API. The general theorem
retains its growth and approximation hypotheses; this numerical example only
illustrates its scalar leaf. -/

example {a : ℝ} (ha : 8 ≤ a) : Real.sqrt (a + 1) ≤ a ^ 2 / 4 := by
  have h := SWEExactMoments.sqrt_growth_le_quarter_square
    (C := 1) (a := a) (by norm_num) (by norm_num [SWEExactMoments.controlRadius]; exact ha)
  simpa using h

example {ε : ℝ} (hε : 0 < ε) :
    0 < SWEExactMoments.quadraticMargin 1 ε :=
  (SWEExactMoments.quadraticMargin_bounds (C := 1) hε).1
