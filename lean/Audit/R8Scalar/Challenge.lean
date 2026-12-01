import Mathlib



noncomputable section
namespace SWECompanionAudit.SWEStaticScalar

/-- The supporting line at one, from Mathlib's weighted AM–GM. -/
theorem power_le_tangent {q x : ℝ} (hq : 0 < q) (hq1 : q < 1) (hx : 0 ≤ x) :
    x ^ q ≤ q * x + (1 - q) := by
  sorry
/-- An actual positive optimizer, characterized by its scalar balance law. -/
theorem power_penalty_isGreatest_of_balance {A q t : ℝ}
    (hq : 0 < q) (hq1 : q < 1) (ht : 0 < t)
    (hb : A * q * t ^ q = t) :
    IsGreatest ((fun r : ℝ => A * r ^ q - r) '' Set.Ici 0)
      (A * t ^ q - t) := by
  sorry
/-- The explicit balance law does not assume any optimization conclusion. -/
theorem optimizer_balance {A q : ℝ} (hA : 0 < A) (hq : 0 < q) (hq1 : q < 1) :
    A * q * ((A*q) ^ (1/(1-q))) ^ q = (A*q) ^ (1/(1-q)) := by
  sorry
/-- The maximum over the nonnegative half-line, with an explicit optimizer. -/
theorem power_penalty_isGreatest {A q : ℝ} (hA : 0 < A) (hq : 0 < q) (hq1 : q < 1) :
    IsGreatest ((fun r : ℝ => A * r ^ q - r) '' Set.Ici 0)
      ((1-q)/q * (A*q) ^ (1/(1-q))) := by
  sorry
/-- Zero coefficient on the strictly positive domain: supremum zero. -/
theorem zero_penalty_isLUB :
    IsLUB ((fun r : ℝ => -r) '' Set.Ioi 0) 0 := by
  sorry
/-- The zero-coefficient supremum is not attained at positive radius. -/
theorem zero_penalty_not_attained {r : ℝ} (hr : 0 < r) : -r ≠ 0 := by
  sorry
/-- Arbitrary positive linear penalty, proved by scaling the global optimum. -/
theorem scaled_power_penalty_isGreatest {A B q : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hq : 0 < q) (hq1 : q < 1) :
    IsGreatest ((fun r : ℝ => A * r ^ q - B * r) '' Set.Ici 0)
      (B * ((1-q)/q * ((A/B)*q) ^ (1/(1-q)))) := by
  sorry
/-- Positive-power change of variable transports the actual global maximum. -/
theorem two_power_isGreatest {A B p s : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hp : 0 < p) (hps : p < s) :
    IsGreatest ((fun x : ℝ => A * x ^ p - B * x ^ s) '' Set.Ici 0)
      (B * ((1-p/s)/(p/s) * ((A/B)*(p/s)) ^ (1/(1-p/s)))) := by
  sorry
/-- Inner static scalar calibration, independent of analytic identification. -/
theorem inner_static_isGreatest {α S z : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hS : 0 < S) (hz : 0 < z) :
    IsGreatest ((fun r : ℝ => z * Real.sqrt S * r ^ (α/4) - r) '' Set.Ici 0)
      ((4-α)/α * (α*z*Real.sqrt S/4) ^ (4/(4-α))) := by
  sorry
/-- The outer scalar maximization with the manuscript's coefficient K. -/
theorem outer_static_isGreatest {α K : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hK : 0 < K) :
    IsGreatest ((fun z : ℝ => K*z^(2/(4-α)) - z^2/2) '' Set.Ici 0)
      ((3-α)/2 * (2*K/(4-α)) ^ ((4-α)/(3-α))) := by
  sorry
/-- Exact scalar M calibration, obtained from its supremum problem. -/
theorem M_static_isGreatest {α S : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hS : 0 < S) :
    IsGreatest ((fun r : ℝ => Real.sqrt S * r ^ (α/4) - r/2) '' Set.Ici 0)
      ((4-α)/4 * (α/2) ^ (α/(4-α)) * S ^ (2/(4-α))) := by
  sorry
/-- A strictly positive optimum excludes the zero endpoint. -/
theorem restrict_positive_domain {f : ℝ → ℝ} {v : ℝ}
    (h : IsGreatest (f '' Set.Ici 0) v) (hv : f 0 < v) :
    IsGreatest (f '' Set.Ioi 0) v := by
  sorry
theorem inner_static_isGreatest_positive {α S z : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hS : 0 < S) (hz : 0 < z) :
    IsGreatest ((fun r : ℝ => z*Real.sqrt S*r^(α/4)-r) '' Set.Ioi 0)
      ((4-α)/α*(α*z*Real.sqrt S/4)^(4/(4-α))) := by
  sorry
theorem M_static_isGreatest_positive {α S : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hS : 0 < S) :
    IsGreatest ((fun r : ℝ => Real.sqrt S*r^(α/4)-r/2) '' Set.Ioi 0)
      ((4-α)/4*(α/2)^(α/(4-α))*S^(2/(4-α))) := by
  sorry
/-- The actual inner scalar supremum; analytic identification is external. -/
def staticInner (α S z : ℝ) : ℝ :=
  sSup ((fun r : ℝ => z * Real.sqrt S * r ^ (α/4) - r) '' Set.Ioi 0)

/-- The actual nested scalar supremum, not a definition by its claimed value. -/
def staticD (α S : ℝ) : ℝ :=
  sSup ((fun z : ℝ => Real.sqrt (staticInner α S z) - z^2/2) '' Set.Ici 0)

/-- BCC scalar variational calibration before its analytic identification. -/
def staticM (α S : ℝ) : ℝ :=
  sSup ((fun r : ℝ => Real.sqrt S * r ^ (α/4) - r/2) '' Set.Ioi 0)

theorem staticM_eq {α S : ℝ} (hα : 0 < α) (hα1 : α < 1) (hS : 0 < S) :
    staticM α S = (4-α)/4*(α/2)^(α/(4-α))*S^(2/(4-α)) := by
  sorry
theorem staticInner_eq {α S z : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hS : 0 < S) (hz : 0 ≤ z) :
    staticInner α S z = (4-α)/α*(α*z*Real.sqrt S/4)^(4/(4-α)) := by
  sorry
/-- Derived square-root coefficient in the outer objective. -/
def staticK (α S : ℝ) : ℝ := Real.sqrt ((4-α)/α) * (α*Real.sqrt S/4)^(2/(4-α))

theorem staticK_pos {α S : ℝ} (hα : 0 < α) (hα1 : α < 1) (hS : 0 < S) :
    0 < staticK α S := by
  sorry
theorem sqrt_staticInner {α S z : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hS : 0 < S) (hz : 0 ≤ z) :
    Real.sqrt (staticInner α S z) = staticK α S * z^(2/(4-α)) := by
  sorry
theorem staticD_eq_K {α S : ℝ} (hα : 0 < α) (hα1 : α < 1) (hS : 0 < S) :
    staticD α S = (3-α)/2*(2*staticK α S/(4-α))^((4-α)/(3-α)) := by
  sorry
/-- Logarithmic normal form used solely to verify exact positive constants. -/
theorem log_staticK {α S : ℝ} (hα : 0 < α) (hα1 : α < 1) (hS : 0 < S) :
    Real.log (staticK α S) = (Real.log (4-α)-Real.log α)/2 +
      (2/(4-α))*(Real.log α + Real.log S/2 - 2*Real.log 2) := by
  sorry
theorem staticD_pos {α S : ℝ} (hα : 0 < α) (hα1 : α < 1) (hS : 0 < S) :
    0 < staticD α S := by
  sorry
/-- Closed D calibration derived from the actual nested scalar suprema. -/
theorem staticD_eq {α S : ℝ} (hα : 0 < α) (hα1 : α < 1) (hS : 0 < S) :
    staticD α S = (3-α)*(α^(α/2)*S/(8*(4-α)^((4-α)/2)))^(1/(3-α)) := by
  sorry
/-- Positivity follows from the proved M supremum formula. -/
theorem staticM_pos {α S : ℝ} (hα : 0 < α) (hα1 : α < 1) (hS : 0 < S) :
    0 < staticM α S := by
  sorry
/-- Eliminate S using the actual scalar M variational value. -/
theorem staticD_eq_M {α S : ℝ} (hα : 0 < α) (hα1 : α < 1) (hS : 0 < S) :
    staticD α S = (3-α)*2^((2-α)/(2*(3-α))) *
      (4-α)^(-(4-α)/(3-α)) * (staticM α S)^((4-α)/(2*(3-α))) := by
  sorry
/-- Exact BCC coefficient normalization; identifying its M with the model is external. -/
theorem staticD_eq_BCC {α S : ℝ} (hα : 0 < α) (hα1 : α < 1) (hS : 0 < S) :
    staticD α S = 2^(-α/(2*(3-α))) * ((3-α)/2) *
      (2*Real.sqrt (staticM α S)/(4-α))^((4-α)/(3-α)) := by
  sorry
/-- At zero control norm the positive-radius supremum is zero. -/
theorem staticInner_zero (α S : ℝ) : staticInner α S 0 = 0 := by
  sorry
/-- No positive radius attains the zero-control value. -/
theorem staticInner_zero_not_attained (α S : ℝ) {r : ℝ} (hr : 0 < r) :
    (0:ℝ)*Real.sqrt S*r^(α/4)-r ≠ staticInner α S 0 := by
  sorry
end SWECompanionAudit.SWEStaticScalar
