module
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Tactic

@[expose] public section
set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal
namespace SWER5

 theorem exp_tail_lintegral {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ)
    (hX : Measurable X) (hX0 : ∀ ω, 0 ≤ X ω)
    {c : ℝ} (hc : 0 ≤ c) (hc1 : c < 1)
    (htail : ∀ t : ℝ, 0 ≤ t → μ {ω | t < X ω} ≤ ENNReal.ofReal (Real.exp (-t))) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (c * X ω)) ∂μ ≤ ENNReal.ofReal (1 / (1-c)) := by
  let g : ℝ → ℝ := fun t => c * Real.exp (c*t)
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hprim (x : ℝ) : ∫ t in 0..x, g t = Real.exp (c*x)-1 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => Real.exp (c*t)) (f' := g)
      (fun t _ => by simpa [g, mul_comm] using ((hasDerivAt_id t).const_mul c).exp)
      (hg.intervalIntegrable 0 x)
    simpa using h
  have hl := lintegral_comp_eq_lintegral_meas_lt_mul μ
    (Eventually.of_forall hX0) hX.aemeasurable (fun t _ => hg.intervalIntegrable 0 t)
    (Eventually.of_forall (fun t => by dsimp [g]; positivity))
  simp_rw [hprim] at hl
  have hi : IntegrableOn (fun t : ℝ => c * Real.exp ((c-1)*t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith : c-1 < 0) 0).const_mul c
  have hival : ∫ t : ℝ in Ioi 0, c * Real.exp ((c-1)*t) = c/(1-c) := by
    rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : c-1 < 0) 0]
    simp only [mul_zero, Real.exp_zero]
    field_simp [ne_of_lt (show c-1 < 0 by linarith), ne_of_gt (show 0 < 1-c by linarith)]
    <;> ring
  have hb : (∫⁻ ω, ENNReal.ofReal (Real.exp (c * X ω)-1) ∂μ) ≤
      ENNReal.ofReal (c/(1-c)) := by
    rw [hl, ← hival, ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall (fun t => by positivity))]
    apply setLIntegral_mono' measurableSet_Ioi
    intro t ht
    calc
      μ {ω | t < X ω} * ENNReal.ofReal (g t) ≤
          ENNReal.ofReal (Real.exp (-t)) * ENNReal.ofReal (g t) :=
        mul_le_mul (htail t (le_of_lt ht)) le_rfl (by positivity) (by positivity)
      _ = ENNReal.ofReal (c * Real.exp ((c-1)*t)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
        congr 1
        dsimp [g]
        rw [← mul_assoc, mul_comm (Real.exp (-t)) c, mul_assoc, ← Real.exp_add]
        congr 2
        ring
  have hn (ω : Ω) : 0 ≤ Real.exp (c * X ω)-1 := by
    exact sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hc (hX0 ω)))
  have heq (ω : Ω) : ENNReal.ofReal (Real.exp (c*X ω)) =
      1 + ENNReal.ofReal (Real.exp (c*X ω)-1) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (hn ω)]
    congr 1
    ring
  simp_rw [heq]
  rw [lintegral_add_left measurable_const]
  simp only [lintegral_const, measure_univ, mul_one]
  calc
    1 + ∫⁻ ω, ENNReal.ofReal (Real.exp (c*X ω)-1) ∂μ ≤
        1 + ENNReal.ofReal (c/(1-c)) := add_le_add le_rfl hb
    _ = ENNReal.ofReal (1/(1-c)) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (by positivity)]
      congr 1
      field_simp
      <;> ring

 theorem exp_tail_integrable_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ)
    (hX : Measurable X) (hX0 : ∀ ω, 0 ≤ X ω)
    {c : ℝ} (hc : 0 ≤ c) (hc1 : c < 1)
    (htail : ∀ t : ℝ, 0 ≤ t → μ {ω | t < X ω} ≤ ENNReal.ofReal (Real.exp (-t))) :
    Integrable (fun ω => Real.exp (c * X ω)) μ ∧
      (∫ ω, Real.exp (c * X ω) ∂μ) ≤ 1/(1-c) := by
  have hb := exp_tail_lintegral μ X hX hX0 hc hc1 htail
  have hm : Measurable (fun ω => Real.exp (c*X ω)) := by fun_prop
  have hn : 0 ≤ᵐ[μ] (fun ω => Real.exp (c*X ω)) := Eventually.of_forall (fun _ => Real.exp_nonneg _)
  have hi : Integrable (fun ω => Real.exp (c*X ω)) μ :=
    (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable hn).mp
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb)
  refine ⟨hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn] at hb
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 1/(1-c))).mp hb

theorem gaussian_radius_integrable_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (rho : Ω → ℝ)
    (hm : Measurable rho) (hn : ∀ ω, 0 ≤ rho ω)
    {R eta : ℝ} (hR : 0 < R) (he : 0 < eta) (he1 : eta ≤ 1)
    (htail : ∀ a : ℝ, 0 ≤ a → μ {ω | a < rho ω} ≤
      ENNReal.ofReal (Real.exp (-R*a^2))) :
    Integrable (fun ω => Real.exp ((1-eta)*R*(rho ω)^2)) μ ∧
      (∫ ω, Real.exp ((1-eta)*R*(rho ω)^2) ∂μ) ≤ 1/eta := by
  have htail' (t : ℝ) (ht : 0 ≤ t) :
      μ {ω | t < R*(rho ω)^2} ≤ ENNReal.ofReal (Real.exp (-t)) := by
    have hs : (Real.sqrt (t/R))^2 = t/R := Real.sq_sqrt (div_nonneg ht hR.le)
    have hr : R * (Real.sqrt (t/R))^2 = t := by rw [hs]; field_simp
    have heq : {ω | t < R*(rho ω)^2} = {ω | Real.sqrt (t/R) < rho ω} := by
      ext ω
      simp only [mem_setOf_eq]
      constructor
      · intro h
        by_contra h'
        have hh : rho ω ≤ Real.sqrt (t/R) := le_of_not_gt h'
        have hsq : (rho ω)^2 ≤ (Real.sqrt (t/R))^2 := sq_le_sq₀ (hn ω) (Real.sqrt_nonneg _) |>.mpr hh
        nlinarith
      · intro h
        have hsq : (Real.sqrt (t/R))^2 < (rho ω)^2 := sq_lt_sq₀ (Real.sqrt_nonneg _) (hn ω) |>.mpr h
        nlinarith
    rw [heq]
    convert htail (Real.sqrt (t/R)) (Real.sqrt_nonneg _) using 1
    congr 2
    nlinarith
  have h := exp_tail_integrable_bound μ (fun ω => R*(rho ω)^2)
    (by fun_prop) (fun ω => mul_nonneg hR.le (sq_nonneg _))
    (show 0 ≤ 1-eta by linarith) (show 1-eta < 1 by linarith) htail'
  simpa only [mul_assoc, sub_sub_cancel] using h

theorem zero_radius_consumer {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {R eta : ℝ}
    (hR : 0 < R) (he : 0 < eta) (he1 : eta ≤ 1) :
    Integrable (fun _ : Ω => Real.exp ((1-eta)*R*(0:ℝ)^2)) μ ∧
      (∫ _ : Ω, Real.exp ((1-eta)*R*(0:ℝ)^2) ∂μ) ≤ 1/eta := by
  apply gaussian_radius_integrable_bound μ (fun _ => 0) measurable_const (fun _ => le_rfl) hR he he1
  intro a ha
  have hempty : {ω : Ω | a < (0:ℝ)} = ∅ := by ext ω; simp [not_lt.mpr ha]
  rw [hempty, measure_empty]
  positivity

end SWER5

namespace SWER5
open scoped Topology

theorem extended_radius_ae_finite {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (rho : Ω → ℝ≥0∞) {R : ℝ} (hR : 0 < R)
    (htail : ∀ a : ℝ, 0 ≤ a → μ {ω | ENNReal.ofReal a < rho ω} ≤
      ENNReal.ofReal (Real.exp (-R*a^2))) :
    ∀ᵐ ω ∂μ, rho ω < ∞ := by
  have hb (t : ℝ) (ht : 0 ≤ t) :
      μ {ω | rho ω = ∞} ≤ ENNReal.ofReal (Real.exp (-t)) := by
    have hs : (Real.sqrt (t/R))^2 = t/R := Real.sq_sqrt (div_nonneg ht hR.le)
    have hr : R*(Real.sqrt (t/R))^2 = t := by rw [hs]; field_simp
    calc
      μ {ω | rho ω = ∞} ≤ μ {ω | ENNReal.ofReal (Real.sqrt (t/R)) < rho ω} := by
        apply measure_mono
        intro ω hω
        simp only [mem_setOf_eq] at hω ⊢
        rw [hω]
        exact ENNReal.ofReal_lt_top
      _ ≤ ENNReal.ofReal (Real.exp (-R*(Real.sqrt (t/R))^2)) :=
        htail _ (Real.sqrt_nonneg _)
      _ = ENNReal.ofReal (Real.exp (-t)) := by congr 2; nlinarith
  have hlim : Tendsto (fun t : ℝ => ENNReal.ofReal (Real.exp (-t))) atTop (𝓝 0) := by
    have h := ENNReal.continuous_ofReal.tendsto (0:ℝ) |>.comp
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using h
  have hz : μ {ω | rho ω = ∞} = 0 := by
    apply le_antisymm _ bot_le
    apply ge_of_tendsto hlim
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    exact hb t ht
  rw [ae_iff]
  simpa only [not_lt, top_le_iff] using hz

theorem extended_radius_toReal_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (rho : Ω → ℝ≥0∞) {R : ℝ} (hR : 0 < R)
    (htail : ∀ a : ℝ, 0 ≤ a → μ {ω | ENNReal.ofReal a < rho ω} ≤
      ENNReal.ofReal (Real.exp (-R*a^2))) :
    ∀ a : ℝ, 0 ≤ a → μ {ω | a < (rho ω).toReal} ≤
      ENNReal.ofReal (Real.exp (-R*a^2)) := by
  intro a ha
  have hf := extended_radius_ae_finite μ rho hR htail
  have he : μ {ω | a < (rho ω).toReal} = μ {ω | ENNReal.ofReal a < rho ω} := by
    apply measure_congr
    filter_upwards [hf] with ω hω
    exact propext (ENNReal.ofReal_lt_iff_lt_toReal ha hω.ne).symm
  rw [he]
  exact htail a ha

theorem extended_radius_integrable_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (rho : Ω → ℝ≥0∞)
    (hm : Measurable rho) {R eta : ℝ} (hR : 0 < R) (he : 0 < eta) (he1 : eta ≤ 1)
    (htail : ∀ a : ℝ, 0 ≤ a → μ {ω | ENNReal.ofReal a < rho ω} ≤
      ENNReal.ofReal (Real.exp (-R*a^2))) :
    (∀ᵐ ω ∂μ, rho ω < ∞) ∧ Measurable (fun ω => (rho ω).toReal) ∧
    Integrable (fun ω => Real.exp ((1-eta)*R*((rho ω).toReal)^2)) μ ∧
    (∫ ω, Real.exp ((1-eta)*R*((rho ω).toReal)^2) ∂μ) ≤ 1/eta := by
  refine ⟨extended_radius_ae_finite μ rho hR htail, hm.ennreal_toReal, ?_⟩
  exact gaussian_radius_integrable_bound μ (fun ω => (rho ω).toReal)
    hm.ennreal_toReal (fun ω => ENNReal.toReal_nonneg) hR he he1
    (extended_radius_toReal_tail μ rho hR htail)

/-- Actual measurable complex observable consumer: integrability is derived from
an almost-everywhere pointwise domination, never assumed. -/
theorem observable_square_integrable_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (rho : Ω → ℝ≥0∞)
    (hm : Measurable rho) (W : Ω → ℂ) (hW : Measurable W)
    {R eta D eps : ℝ} (hR : 0 < R) (he : 0 < eta) (he1 : eta ≤ 1)
    (htail : ∀ a : ℝ, 0 ≤ a → μ {ω | ENNReal.ofReal a < rho ω} ≤
      ENNReal.ofReal (Real.exp (-R*a^2)))
    (hdom : ∀ᵐ ω ∂μ, ‖W ω‖^2 ≤ Real.exp (2*R*(D+eps)) *
      Real.exp ((1-eta)*R*((rho ω).toReal)^2)) :
    (∀ᵐ ω ∂μ, rho ω < ∞) ∧ Integrable (fun ω => ‖W ω‖^2) μ ∧
    (∫ ω, ‖W ω‖^2 ∂μ) ≤ Real.exp (2*R*(D+eps))/eta := by
  obtain ⟨hf, hreal, hi, hb⟩ := extended_radius_integrable_bound μ rho hm hR he he1 htail
  have hmajor := hi.const_mul (Real.exp (2*R*(D+eps)))
  have hw : Integrable (fun ω => ‖W ω‖^2) μ :=
    hmajor.mono_nonneg (by fun_prop) (Eventually.of_forall (fun ω => sq_nonneg _)) hdom
  refine ⟨hf, hw, ?_⟩
  calc
    (∫ ω, ‖W ω‖^2 ∂μ) ≤ ∫ ω, Real.exp (2*R*(D+eps)) *
        Real.exp ((1-eta)*R*((rho ω).toReal)^2) ∂μ := integral_mono_ae hw hmajor hdom
    _ = Real.exp (2*R*(D+eps)) * ∫ ω, Real.exp ((1-eta)*R*((rho ω).toReal)^2) ∂μ :=
      integral_const_mul _ _
    _ ≤ Real.exp (2*R*(D+eps)) * (1/eta) := mul_le_mul_of_nonneg_left hb (Real.exp_nonneg _)
    _ = Real.exp (2*R*(D+eps))/eta := by ring

end SWER5

namespace SWER5

/-- A genuine infinity on a null singleton is compatible with every tail premise. -/
theorem null_infinity_fixture :
    Measurable (fun x : ℝ => if x=1 then (∞:ℝ≥0∞) else 0) ∧
    (∀ a : ℝ, 0 ≤ a → Measure.dirac (0:ℝ)
      {x : ℝ | ENNReal.ofReal a < (if x=1 then (∞:ℝ≥0∞) else 0)} ≤
      ENNReal.ofReal (Real.exp (-a^2))) ∧
    (∀ᵐ x : ℝ ∂Measure.dirac (0:ℝ), (if x=1 then (∞:ℝ≥0∞) else 0) < ∞) ∧
    ¬ (∀ x : ℝ, (if x=1 then (∞:ℝ≥0∞) else 0) < ∞) := by
  have hm : Measurable (fun x : ℝ => if x=1 then (∞:ℝ≥0∞) else 0) := by
    exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const measurable_const
  have ht (a : ℝ) (_ha : 0 ≤ a) : Measure.dirac (0:ℝ)
      {x : ℝ | ENNReal.ofReal a < (if x=1 then (∞:ℝ≥0∞) else 0)} ≤
      ENNReal.ofReal (Real.exp (-a^2)) := by
    simp [Measure.dirac_apply]
  refine ⟨hm, ht, ?_, ?_⟩
  · apply extended_radius_ae_finite (Measure.dirac (0:ℝ)) _ (R:=1) (by norm_num)
    simpa using ht
  · intro hall
    have h := hall 1
    simpa using h

/-- Totalized toReal(top)=0 can satisfy a real tail while the radius is infinite surely. -/
theorem top_toReal_false_friend :
    (∀ a : ℝ, 0 ≤ a → Measure.dirac (0:ℝ)
      {x : ℝ | a < (∞:ℝ≥0∞).toReal} ≤ ENNReal.ofReal (Real.exp (-a^2))) ∧
    ¬ (∀ᵐ _x : ℝ ∂Measure.dirac (0:ℝ), (∞:ℝ≥0∞) < ∞) := by
  constructor
  · intro a ha
    simp [not_lt.mpr ha]
  · simp

/-- A complex observable evaluated under the real null-infinity fixture. -/
theorem null_infinity_observable_consumer :
    Integrable (fun _ : ℝ => ‖(1:ℂ)‖^2) (Measure.dirac (0:ℝ)) ∧
    (∫ _ : ℝ, ‖(1:ℂ)‖^2 ∂Measure.dirac (0:ℝ)) ≤ 2 := by
  obtain ⟨hm, ht, _, _⟩ := null_infinity_fixture
  have h := observable_square_integrable_bound (Measure.dirac (0:ℝ))
    (fun x : ℝ => if x=1 then (∞:ℝ≥0∞) else 0) hm
    (fun _ : ℝ => (1:ℂ)) measurable_const (R:=1) (eta:=1/2) (D:=0) (eps:=0)
    (by norm_num) (by norm_num) (by norm_num) (by simpa using ht)
    (Eventually.of_forall (fun x => by split_ifs <;> norm_num))
  simpa using h.2

/-- A fourth-moment estimate gives the half-probability event for the
rescaled norm. For cutoff noise, the fourth-moment estimate is an input. -/
theorem fourth_moment_half_probability {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : Ω → E) (hY : Measurable Y)
    {R L : ℝ} (hR : 0 < R) (hL : 0 < L)
    (hInt : Integrable (fun ω => ‖Y ω‖ ^ 4) μ)
    (hMoment : (∫ ω, ‖Y ω‖ ^ 4 ∂μ) ≤ L * (R + 1)) :
    (1 / 2 : ℝ≥0∞) ≤
      μ {ω | ‖Y ω‖ / Real.sqrt R ≤ (2 * L * (R + 1)) ^ (1 / 4 : ℝ) / Real.sqrt R} := by
  let A : ℝ := 2 * L * (R + 1)
  have hA : 0 < A := by dsimp [A]; positivity
  let r : ℝ := A ^ (1 / 4 : ℝ)
  have hr4 : r ^ 4 = A := by
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hA.le]
    norm_num
  let tail : Set Ω := {ω | A ≤ ‖Y ω‖ ^ 4}
  have hTailMeas : MeasurableSet tail :=
    measurableSet_le measurable_const (hY.norm.pow_const 4)
  have hMarkov : A * μ.real tail ≤ L * (R + 1) :=
    (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun ω => by positivity) hInt A).trans
      hMoment
  have hTail : μ.real tail ≤ 1 / 2 := by
    calc
      μ.real tail ≤ (L * (R + 1)) / A :=
        (le_div_iff₀ hA).2 (by simpa only [mul_comm] using hMarkov)
      _ = 1 / 2 := by
        apply (div_eq_iff hA.ne').2
        dsimp [A]
        ring
  have hGood : (1 / 2 : ℝ) ≤ μ.real tailᶜ := by
    rw [measureReal_compl hTailMeas]
    simpa using (show (1 / 2 : ℝ) ≤ 1 - μ.real tail by linarith)
  have hSub : tailᶜ ⊆ {ω | ‖Y ω‖ / Real.sqrt R ≤ r / Real.sqrt R} := by
    intro ω hω
    apply (div_le_div_iff_of_pos_right (Real.sqrt_pos.2 hR)).2
    by_contra! h
    have hPow : r ^ 4 ≤ ‖Y ω‖ ^ 4 :=
      pow_le_pow_left₀ (Real.rpow_nonneg hA.le _) h.le 4
    exact hω (by simpa [tail, hr4] using hPow)
  have hResult := ENNReal.ofReal_le_ofReal (hGood.trans (measureReal_mono (μ := μ) hSub))
  simpa [ofReal_measureReal, r, A] using hResult

end SWER5
