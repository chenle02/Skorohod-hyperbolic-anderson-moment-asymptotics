import SWEExactMomentsR8.Scalar
open SWEStaticScalar
example {A q : ℝ} (hA : 0 < A) (hq : 0 < q) (hq1 : q < 1) :
    IsGreatest ((fun r : ℝ => A*r^q-r) '' Set.Ici 0)
      ((1-q)/q*(A*q)^(1/(1-q))) := power_penalty_isGreatest hA hq hq1
example {α S : ℝ} (ha : 0 < α) (ha1 : α < 1) (hS : 0 < S) :
    staticD α S = (3-α)*(α^(α/2)*S/(8*(4-α)^((4-α)/2)))^(1/(3-α)) :=
  staticD_eq ha ha1 hS
example {α S : ℝ} (ha : 0 < α) (ha1 : α < 1) (hS : 0 < S) :
    staticD α S = 2^(-α/(2*(3-α)))*((3-α)/2)*
      (2*Real.sqrt (staticM α S)/(4-α))^((4-α)/(3-α)) := staticD_eq_BCC ha ha1 hS
example (α S : ℝ) : staticInner α S 0 = 0 := staticInner_zero α S
example (α S : ℝ) {r : ℝ} (hr : 0 < r) :
    (0:ℝ)*Real.sqrt S*r^(α/4)-r ≠ staticInner α S 0 := staticInner_zero_not_attained α S hr
