module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Tactic

public section

noncomputable section
namespace SWEStaticScalar

/-- The supporting line at one, from Mathlib's weighted AM–GM. -/
theorem power_le_tangent {q x : ℝ} (hq : 0 < q) (hq1 : q < 1) (hx : 0 ≤ x) :
    x ^ q ≤ q * x + (1 - q) := by
  have h := Real.geom_mean_le_arith_mean2_weighted hq.le (by linarith : 0 ≤ 1-q)
    hx (by norm_num : (0:ℝ) ≤ 1) (by ring : q + (1-q) = 1)
  simpa using h

/-- An actual positive optimizer, characterized by its scalar balance law. -/
theorem power_penalty_isGreatest_of_balance {A q t : ℝ}
    (hq : 0 < q) (hq1 : q < 1) (ht : 0 < t)
    (hb : A * q * t ^ q = t) :
    IsGreatest ((fun r : ℝ => A * r ^ q - r) '' Set.Ici 0)
      (A * t ^ q - t) := by
  refine ⟨⟨t, ht.le, rfl⟩, ?_⟩
  rintro y ⟨r, hr, rfl⟩
  have h := power_le_tangent hq hq1 (div_nonneg hr ht.le)
  rw [Real.div_rpow hr ht.le] at h
  have htq : 0 < t ^ q := Real.rpow_pos_of_pos ht q
  have hmul := (div_le_iff₀ htq).mp h
  have hA : 0 < A := by nlinarith [mul_pos hq htq]
  have hmulA := mul_le_mul_of_nonneg_left hmul hA.le
  have he : A * (q * (r / t) + (1-q)) * t ^ q = r + A * t ^ q - t := by
    field_simp
    nlinarith [congrArg (fun x : ℝ => x * r) hb,
      congrArg (fun x : ℝ => x * t) hb]
  nlinarith

/-- The explicit balance law does not assume any optimization conclusion. -/
theorem optimizer_balance {A q : ℝ} (hA : 0 < A) (hq : 0 < q) (hq1 : q < 1) :
    A * q * ((A*q) ^ (1/(1-q))) ^ q = (A*q) ^ (1/(1-q)) := by
  have hp : 0 < A*q := mul_pos hA hq
  rw [← Real.rpow_mul hp.le]
  conv_lhs => lhs; rw [← Real.rpow_one (A*q)]
  rw [← Real.rpow_add hp]
  congr 1
  field_simp
  ring

/-- The maximum over the nonnegative half-line, with an explicit optimizer. -/
theorem power_penalty_isGreatest {A q : ℝ} (hA : 0 < A) (hq : 0 < q) (hq1 : q < 1) :
    IsGreatest ((fun r : ℝ => A * r ^ q - r) '' Set.Ici 0)
      ((1-q)/q * (A*q) ^ (1/(1-q))) := by
  have ht : 0 < (A*q) ^ (1/(1-q)) := Real.rpow_pos_of_pos (mul_pos hA hq) _
  have hb := optimizer_balance hA hq hq1
  convert power_penalty_isGreatest_of_balance hq hq1 ht hb using 1
  have he : A * ((A*q) ^ (1/(1-q))) ^ q = (A*q) ^ (1/(1-q)) / q := by
    apply (eq_div_iff hq.ne').mpr
    nlinarith [hb]
  rw [he]
  field_simp
  <;> ring

/-- Zero coefficient on the strictly positive domain: supremum zero. -/
theorem zero_penalty_isLUB :
    IsLUB ((fun r : ℝ => -r) '' Set.Ioi 0) 0 := by
  constructor
  · rintro y ⟨r, hr, rfl⟩
    exact neg_nonpos.mpr hr.le
  · intro b hb
    by_contra hn
    have hneg : b < 0 := lt_of_not_ge hn
    have hmem : -(-b/2) ∈ ((fun r : ℝ => -r) '' Set.Ioi 0) :=
      ⟨-b/2, by change 0 < -b/2; linarith, rfl⟩
    have := hb hmem
    linarith

/-- The zero-coefficient supremum is not attained at positive radius. -/
theorem zero_penalty_not_attained {r : ℝ} (hr : 0 < r) : -r ≠ 0 := by
  linarith

/-- Arbitrary positive linear penalty, proved by scaling the global optimum. -/
theorem scaled_power_penalty_isGreatest {A B q : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hq : 0 < q) (hq1 : q < 1) :
    IsGreatest ((fun r : ℝ => A * r ^ q - B * r) '' Set.Ici 0)
      (B * ((1-q)/q * ((A/B)*q) ^ (1/(1-q)))) := by
  obtain ⟨⟨t, ht, he⟩, hu⟩ := power_penalty_isGreatest (div_pos hA hB) hq hq1
  have ident (r : ℝ) : A * r^q - B*r = B*((A/B)*r^q-r) := by
    field_simp
    <;> ring
  constructor
  · refine ⟨t, ht, ?_⟩
    dsimp only at he ⊢
    rw [ident, he]
  · rintro y ⟨r, hr, rfl⟩
    dsimp only
    rw [ident]
    exact mul_le_mul_of_nonneg_left (hu ⟨r, hr, rfl⟩) hB.le

/-- Positive-power change of variable transports the actual global maximum. -/
theorem two_power_isGreatest {A B p s : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hp : 0 < p) (hps : p < s) :
    IsGreatest ((fun x : ℝ => A * x ^ p - B * x ^ s) '' Set.Ici 0)
      (B * ((1-p/s)/(p/s) * ((A/B)*(p/s)) ^ (1/(1-p/s)))) := by
  have hs : 0 < s := lt_trans hp hps
  have hq : 0 < p/s := div_pos hp hs
  have hq1 : p/s < 1 := (div_lt_one hs).mpr hps
  have ident (x : ℝ) (hx : 0 ≤ x) : (x ^ s) ^ (p/s) = x ^ p := by
    rw [← Real.rpow_mul hx]
    congr 1
    field_simp
  obtain ⟨⟨r, hr, he⟩, hu⟩ := scaled_power_penalty_isGreatest hA hB hq hq1
  constructor
  · refine ⟨r ^ s⁻¹, Real.rpow_nonneg hr _, ?_⟩
    dsimp only at he ⊢
    have hback : (r ^ s⁻¹) ^ s = r := Real.rpow_inv_rpow hr hs.ne'
    rw [← ident _ (Real.rpow_nonneg hr _), hback]
    exact he
  · rintro y ⟨x, hx, rfl⟩
    have h := hu ⟨x ^ s, Real.rpow_nonneg hx _, rfl⟩
    dsimp only at h ⊢
    rwa [ident x hx] at h

/-- Inner static scalar calibration, independent of analytic identification. -/
theorem inner_static_isGreatest {α S z : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hS : 0 < S) (hz : 0 < z) :
    IsGreatest ((fun r : ℝ => z * Real.sqrt S * r ^ (α/4) - r) '' Set.Ici 0)
      ((4-α)/α * (α*z*Real.sqrt S/4) ^ (4/(4-α))) := by
  have h := power_penalty_isGreatest (mul_pos hz (Real.sqrt_pos.mpr hS))
    (by positivity : 0 < α/4) (by linarith : α/4 < 1)
  have e1 : (1-α/4)/(α/4) = (4-α)/α := by field_simp <;> ring
  have e2 : z*Real.sqrt S*(α/4) = α*z*Real.sqrt S/4 := by ring
  have e3 : 1/(1-α/4) = 4/(4-α) := by field_simp <;> ring
  simpa only [e1,e2,e3] using h

/-- The outer scalar maximization with the manuscript's coefficient K. -/
theorem outer_static_isGreatest {α K : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hK : 0 < K) :
    IsGreatest ((fun z : ℝ => K*z^(2/(4-α)) - z^2/2) '' Set.Ici 0)
      ((3-α)/2 * (2*K/(4-α)) ^ ((4-α)/(3-α))) := by
  have hm : 0 < 4-α := by linarith
  have hp : 0 < 2/(4-α) := div_pos (by norm_num) hm
  have hps : 2/(4-α) < 2 := (div_lt_iff₀ hm).mpr (by linarith)
  have h := two_power_isGreatest hK (by norm_num : (0:ℝ)<1/2) hp hps
  have e1 : (1/2:ℝ)*((1-(2/(4-α))/2)/((2/(4-α))/2)) = (3-α)/2 := by field_simp <;> ring
  have e2 : (K/(1/2))*((2/(4-α))/2) = 2*K/(4-α) := by ring
  have e3 : 1/(1-(2/(4-α))/2) = (4-α)/(3-α) := by field_simp <;> ring
  have he (z : ℝ) : K*z^(2/(4-α)) - (1/2)*z^(2:ℝ) = K*z^(2/(4-α)) - z^2/2 := by
    rw [Real.rpow_two]; ring
  simp only [← mul_assoc, e1, e2, e3, he] at h
  exact h

/-- Exact scalar M calibration, obtained from its supremum problem. -/
theorem M_static_isGreatest {α S : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hS : 0 < S) :
    IsGreatest ((fun r : ℝ => Real.sqrt S * r ^ (α/4) - r/2) '' Set.Ici 0)
      ((4-α)/4 * (α/2) ^ (α/(4-α)) * S ^ (2/(4-α))) := by
  have hm : 0 < 4-α := by linarith
  have ha2 : 0 < α/2 := by positivity
  have h := scaled_power_penalty_isGreatest (Real.sqrt_pos.mpr hS)
    (by norm_num : (0:ℝ)<1/2) (by positivity : 0<α/4) (by linarith : α/4<1)
  have e1 : (1-α/4)/(α/4) = (4-α)/α := by field_simp
  have e2 : (Real.sqrt S/(1/2))*(α/4) = (α/2)*Real.sqrt S := by ring
  have e3 : 1/(1-α/4) = 4/(4-α) := by field_simp
  have ep : ((α/2)*Real.sqrt S) ^ (4/(4-α)) =
      (α/2) * (α/2) ^ (α/(4-α)) * S ^ (2/(4-α)) := by
    rw [Real.mul_rpow ha2.le (Real.sqrt_nonneg S), Real.sqrt_eq_rpow,
      ← Real.rpow_mul hS.le]
    have ee : (1/2:ℝ)*(4/(4-α)) = 2/(4-α) := by ring
    rw [ee]
    have ee2 : 4/(4-α) = 1+α/(4-α) := by field_simp; ring
    conv_lhs => lhs; rw [ee2, Real.rpow_add ha2, Real.rpow_one]
  have coeff : (1/2:ℝ)*((4-α)/α*((α/2)*(α/2)^(α/(4-α))*S^(2/(4-α)))) =
      (4-α)/4*(α/2)^(α/(4-α))*S^(2/(4-α)) := by field_simp; ring
  have he (r : ℝ) : Real.sqrt S*r^(α/4)-(1/2)*r = Real.sqrt S*r^(α/4)-r/2 := by ring
  simpa only [e1,e2,e3,ep,coeff,he] using h

/-- A strictly positive optimum excludes the zero endpoint. -/
theorem restrict_positive_domain {f : ℝ → ℝ} {v : ℝ}
    (h : IsGreatest (f '' Set.Ici 0) v) (hv : f 0 < v) :
    IsGreatest (f '' Set.Ioi 0) v := by
  obtain ⟨⟨r, hr, he⟩, hu⟩ := h
  have hrp : 0 < r := by
    by_contra hn
    have hr0 : r = 0 := le_antisymm (le_of_not_gt hn) hr
    subst r
    linarith
  exact ⟨⟨r, hrp, he⟩, fun _ ⟨x, hx, hxy⟩ => hu ⟨x, (show (0:ℝ) < x from hx).le, hxy⟩⟩

theorem inner_static_isGreatest_positive {α S z : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hS : 0 < S) (hz : 0 < z) :
    IsGreatest ((fun r : ℝ => z*Real.sqrt S*r^(α/4)-r) '' Set.Ioi 0)
      ((4-α)/α*(α*z*Real.sqrt S/4)^(4/(4-α))) := by
  apply restrict_positive_domain (inner_static_isGreatest hα hα1 hS hz)
  have hm : 0 < 4-α := by linarith
  have ha4 : α/4 ≠ 0 := ne_of_gt (by positivity)
  simp only [Real.zero_rpow ha4, mul_zero, sub_zero]
  positivity

theorem M_static_isGreatest_positive {α S : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hS : 0 < S) :
    IsGreatest ((fun r : ℝ => Real.sqrt S*r^(α/4)-r/2) '' Set.Ioi 0)
      ((4-α)/4*(α/2)^(α/(4-α))*S^(2/(4-α))) := by
  apply restrict_positive_domain (M_static_isGreatest hα hα1 hS)
  have hm : 0 < 4-α := by linarith
  have ha4 : α/4 ≠ 0 := ne_of_gt (by positivity)
  simp only [Real.zero_rpow ha4, mul_zero, zero_div, sub_zero]
  positivity

/-- The actual inner scalar supremum; analytic identification is external. -/
def staticInner (α S z : ℝ) : ℝ :=
  sSup ((fun r : ℝ => z * Real.sqrt S * r ^ (α/4) - r) '' Set.Ioi 0)

/-- The actual nested scalar supremum, not a definition by its claimed value. -/
def staticD (α S : ℝ) : ℝ :=
  sSup ((fun z : ℝ => Real.sqrt (staticInner α S z) - z^2/2) '' Set.Ici 0)

/-- Balan–Chen–Chen (BCC) scalar variational calibration before its analytic identification. -/
def staticM (α S : ℝ) : ℝ :=
  sSup ((fun r : ℝ => Real.sqrt S * r ^ (α/4) - r/2) '' Set.Ioi 0)

theorem staticM_eq {α S : ℝ} (hα : 0 < α) (hα1 : α < 1) (hS : 0 < S) :
    staticM α S = (4-α)/4*(α/2)^(α/(4-α))*S^(2/(4-α)) :=
  (M_static_isGreatest_positive hα hα1 hS).csSup_eq

theorem staticInner_eq {α S z : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hS : 0 < S) (hz : 0 ≤ z) :
    staticInner α S z = (4-α)/α*(α*z*Real.sqrt S/4)^(4/(4-α)) := by
  rcases hz.eq_or_lt with he | he
  · subst z
    have hgreat := zero_penalty_isLUB.csSup_eq (show ((fun r : ℝ => -r) '' Set.Ioi 0).Nonempty from
      ⟨-1, ⟨1, by norm_num, rfl⟩⟩)
    have hex : (4:ℝ)/(4-α) ≠ 0 := ne_of_gt (div_pos (by norm_num) (by linarith))
    simpa [staticInner, Real.zero_rpow hex] using hgreat
  · exact (inner_static_isGreatest_positive hα hα1 hS he).csSup_eq

/-- Derived square-root coefficient in the outer objective. -/
def staticK (α S : ℝ) : ℝ := Real.sqrt ((4-α)/α) * (α*Real.sqrt S/4)^(2/(4-α))

theorem staticK_pos {α S : ℝ} (hα : 0 < α) (hα1 : α < 1) (hS : 0 < S) :
    0 < staticK α S := by
  unfold staticK
  apply mul_pos
  · exact Real.sqrt_pos.mpr (div_pos (by linarith) hα)
  · apply Real.rpow_pos_of_pos
    positivity

theorem sqrt_staticInner {α S z : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hS : 0 < S) (hz : 0 ≤ z) :
    Real.sqrt (staticInner α S z) = staticK α S * z^(2/(4-α)) := by
  have hm : 0 < 4-α := by linarith
  rw [staticInner_eq hα hα1 hS hz, Real.sqrt_mul (div_pos hm hα).le]
  conv_lhs => rhs; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity : 0 ≤ α*z*Real.sqrt S/4)]
  have he : (4/(4-α))*(1/2:ℝ) = 2/(4-α) := by ring
  rw [he]
  have hb : α*z*Real.sqrt S/4 = (α*Real.sqrt S/4)*z := by ring
  rw [hb, Real.mul_rpow (by positivity) hz]
  exact (mul_assoc _ _ _).symm

theorem staticD_eq_K {α S : ℝ} (hα : 0 < α) (hα1 : α < 1) (hS : 0 < S) :
    staticD α S = (3-α)/2*(2*staticK α S/(4-α))^((4-α)/(3-α)) := by
  have he : ((fun z : ℝ => Real.sqrt (staticInner α S z)-z^2/2) '' Set.Ici 0) =
      ((fun z : ℝ => staticK α S*z^(2/(4-α))-z^2/2) '' Set.Ici 0) := by
    apply Set.image_congr
    intro z hz
    rw [sqrt_staticInner hα hα1 hS hz]
  unfold staticD
  rw [he]
  exact (outer_static_isGreatest hα hα1 (staticK_pos hα hα1 hS)).csSup_eq

/-- Logarithmic normal form used solely to verify exact positive constants. -/
theorem log_staticK {α S : ℝ} (hα : 0 < α) (hα1 : α < 1) (hS : 0 < S) :
    Real.log (staticK α S) = (Real.log (4-α)-Real.log α)/2 +
      (2/(4-α))*(Real.log α + Real.log S/2 - 2*Real.log 2) := by
  have hm : 0 < 4-α := by linarith
  have h4 : Real.log 4 = 2*Real.log 2 := by
    rw [show (4:ℝ)=2*2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    ring
  unfold staticK
  simp (disch := positivity) only [Real.log_mul, Real.log_div, Real.log_rpow, Real.log_sqrt]
  rw [h4]

theorem staticD_pos {α S : ℝ} (hα : 0 < α) (hα1 : α < 1) (hS : 0 < S) :
    0 < staticD α S := by
  rw [staticD_eq_K hα hα1 hS]
  have hk := staticK_pos hα hα1 hS
  have hm : 0 < 4-α := by linarith
  have hκ : 0 < 3-α := by linarith
  positivity

/-- Closed D calibration derived from the actual nested scalar suprema. -/
theorem staticD_eq {α S : ℝ} (hα : 0 < α) (hα1 : α < 1) (hS : 0 < S) :
    staticD α S = (3-α)*(α^(α/2)*S/(8*(4-α)^((4-α)/2)))^(1/(3-α)) := by
  have hm : 0 < 4-α := by linarith
  have hκ : 0 < 3-α := by linarith
  have hk := staticK_pos hα hα1 hS
  apply Real.log_injOn_pos (staticD_pos hα hα1 hS) (by change (0:ℝ) < _; positivity)
  rw [staticD_eq_K hα hα1 hS]
  simp (disch := positivity) only [Real.log_mul, Real.log_div, Real.log_rpow]
  rw [log_staticK hα hα1 hS]
  have h8 : Real.log 8 = 3*Real.log 2 := by
    rw [show (8:ℝ)=2^3 by norm_num, Real.log_pow]
    norm_num
  rw [h8]
  field_simp
  ring

/-- Positivity follows from the proved M supremum formula. -/
theorem staticM_pos {α S : ℝ} (hα : 0 < α) (hα1 : α < 1) (hS : 0 < S) :
    0 < staticM α S := by
  rw [staticM_eq hα hα1 hS]
  have hm : 0 < 4-α := by linarith
  positivity

/-- Eliminate S using the actual scalar M variational value. -/
theorem staticD_eq_M {α S : ℝ} (hα : 0 < α) (hα1 : α < 1) (hS : 0 < S) :
    staticD α S = (3-α)*2^((2-α)/(2*(3-α))) *
      (4-α)^(-(4-α)/(3-α)) * (staticM α S)^((4-α)/(2*(3-α))) := by
  have hm : 0 < 4-α := by linarith
  have hκ : 0 < 3-α := by linarith
  have hM := staticM_pos hα hα1 hS
  apply Real.log_injOn_pos (staticD_pos hα hα1 hS) (by change (0:ℝ) < _; positivity)
  rw [staticD_eq hα hα1 hS, staticM_eq hα hα1 hS]
  simp (disch := positivity) only [Real.log_mul, Real.log_div, Real.log_rpow]
  have h4 : Real.log 4 = 2*Real.log 2 := by
    rw [show (4:ℝ)=2^2 by norm_num, Real.log_pow]
    norm_num
  have h8 : Real.log 8 = 3*Real.log 2 := by
    rw [show (8:ℝ)=2^3 by norm_num, Real.log_pow]
    norm_num
  rw [h4,h8]
  field_simp
  ring

/-- Exact BCC coefficient normalization; identifying its M with the model is external. -/
theorem staticD_eq_BCC {α S : ℝ} (hα : 0 < α) (hα1 : α < 1) (hS : 0 < S) :
    staticD α S = 2^(-α/(2*(3-α))) * ((3-α)/2) *
      (2*Real.sqrt (staticM α S)/(4-α))^((4-α)/(3-α)) := by
  have hm : 0 < 4-α := by linarith
  have hκ : 0 < 3-α := by linarith
  have hM := staticM_pos hα hα1 hS
  apply Real.log_injOn_pos (staticD_pos hα hα1 hS) (by change (0:ℝ) < _; positivity)
  rw [staticD_eq_M hα hα1 hS]
  simp (disch := positivity) only [Real.log_mul, Real.log_div, Real.log_rpow, Real.log_sqrt]
  field_simp
  ring

/-- At zero control norm the positive-radius supremum is zero. -/
theorem staticInner_zero (α S : ℝ) : staticInner α S 0 = 0 := by
  have h := zero_penalty_isLUB.csSup_eq (show ((fun r : ℝ => -r) '' Set.Ioi 0).Nonempty from
    ⟨-1, ⟨1, by norm_num, rfl⟩⟩)
  simpa [staticInner] using h

/-- No positive radius attains the zero-control value. -/
theorem staticInner_zero_not_attained (α S : ℝ) {r : ℝ} (hr : 0 < r) :
    (0:ℝ)*Real.sqrt S*r^(α/4)-r ≠ staticInner α S 0 := by
  simpa [staticInner_zero] using zero_penalty_not_attained hr

end SWEStaticScalar
