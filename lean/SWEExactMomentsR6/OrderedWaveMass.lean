module

public import SWEExactMomentsR6.OrderedWaveKernel
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

@[expose] public section
set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace SWEColored

open SWER6Amplitude

/-- The spatial wave mass in nonnegative-integral form for Tonelli's theorem. -/
theorem waveKernel_lintegral_space {R t : ℝ} (hR : 0 < R) (_ht : 0 ≤ t) (x : ℝ) :
    (∫⁻ y : ℝ, ENNReal.ofReal (waveKernel R t (x - y))) = ENNReal.ofReal t := by
  have he : (fun y : ℝ => ENNReal.ofReal (waveKernel R t (x - y))) =
      (Ioo (x - R * t) (x + R * t)).indicator (fun _ => ENNReal.ofReal (1 / (2 * R))) := by
    funext y
    have hset : |x - y| < R * t ↔ y ∈ Ioo (x - R * t) (x + R * t) := by
      rw [abs_lt]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    by_cases h : |x - y| < R * t
    · simp [waveKernel, h, Set.indicator_of_mem (hset.mp h)]
    · simp [waveKernel, h, Set.indicator_of_notMem (mt hset.mpr h)]
  rw [he, lintegral_indicator_const measurableSet_Ioo, Real.volume_Ioo]
  have hlength : x + R * t - (x - R * t) = 2 * R * t := by ring
  rw [hlength, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

/-- The last time integral advances the factorial mass by two powers. -/
theorem orderedWave_time_lintegral (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∫⁻ s in Ioo 0 t, ENNReal.ofReal (s ^ k / (k.factorial : ℝ) * (t - s))) =
      ENNReal.ofReal (t ^ (k + 2) / ((k + 2).factorial : ℝ)) := by
  have hcont : Continuous (fun s : ℝ => s ^ k / (k.factorial : ℝ) * (t - s)) := by
    fun_prop
  have hi : IntegrableOn (fun s : ℝ => s ^ k / (k.factorial : ℝ) * (t - s)) (Ioo 0 t) :=
    hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hn : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Ioo 0 t)]
      (fun s : ℝ => s ^ k / (k.factorial : ℝ) * (t - s)) :=
    (ae_restrict_mem measurableSet_Ioo).mono fun s hs =>
      mul_nonneg (div_nonneg (pow_nonneg hs.1.le _) (by positivity)) (sub_nonneg.2 hs.2.le)
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn]
  congr 1
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht]
  have he : (fun s : ℝ => s ^ k / (k.factorial : ℝ) * (t - s)) =
      fun s : ℝ => (t * s ^ k - s ^ (k + 1)) / (k.factorial : ℝ) := by
    funext s
    rw [pow_succ]
    ring
  have hmain : Continuous (fun s : ℝ => t * s ^ k) := by fun_prop
  have hnext : Continuous (fun s : ℝ => s ^ (k + 1)) := by fun_prop
  simp_rw [he]
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_sub (hmain.intervalIntegrable 0 t) (hnext.intervalIntegrable 0 t),
    intervalIntegral.integral_const_mul, integral_pow, integral_pow]
  simp only [zero_pow (Nat.succ_ne_zero _), sub_zero]
  have hk : (k.factorial : ℝ) ≠ 0 := by positivity
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
  rw [Nat.factorial_succ (k + 1), Nat.factorial_succ k]
  push_cast
  rw [show k + 1 + 1 = k + 2 from rfl, pow_succ t (k + 1)]
  field_simp
  ring

/-- Product measure for a finite chain with times restricted to a set. -/
noncomputable def orderedChainMeasure (S : Set ℝ) (n : ℕ) : Measure (Fin n → ℝ × ℝ) :=
  Measure.pi fun _ => ((volume : Measure ℝ).restrict S).prod volume

/-- The integral mass of the concrete ordered chain. The time set may be
the open simplex box `(0,t)` or a larger box such as `[0,1]`. -/
theorem orderedWaveKernel_lintegral {R : ℝ} (hR : 0 < R) {S : Set ℝ}
    (n : ℕ) (p : ℝ × ℝ) (ht : 0 ≤ p.1) (hsub : Ioo 0 p.1 ⊆ S) :
    (∫⁻ points, ENNReal.ofReal (orderedWaveKernel R points p) ∂orderedChainMeasure S n) =
      ENNReal.ofReal (p.1 ^ (2 * n) / ((2 * n).factorial : ℝ)) := by
  classical
  induction n generalizing p with
  | zero =>
    simp [orderedWaveKernel, orderedChainMeasure]
  | succ n ih =>
    have : SigmaFinite (orderedChainMeasure S n) := by
      unfold orderedChainMeasure
      infer_instance
    let m : Measure (ℝ × ℝ) := ((volume : Measure ℝ).restrict S).prod volume
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ × ℝ) (Fin.last n)
    have hmp : MeasurePreserving e (orderedChainMeasure S (n+1))
        (m.prod (orderedChainMeasure S n)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => m) (Fin.last n)
    let F (a : (ℝ × ℝ) × (Fin n → ℝ × ℝ)) :=
      ENNReal.ofReal (orderedWaveKernel R (e.symm a) p)
    have hF : Measurable F := by
      exact ((measurable_orderedWaveKernel (n+1) R).comp
        (e.symm.measurable.prodMk measurable_const)).ennreal_ofReal
    have hcomp : (fun points => F (e points)) =
        (fun points => ENNReal.ofReal (orderedWaveKernel R points p)) := by
      funext points
      simp [F]
    rw [← hcomp, hmp.lintegral_comp hF, lintegral_prod _ hF.aemeasurable]
    have hlast (q : ℝ × ℝ) (points : Fin n → ℝ × ℝ) :
        F (q, points) = if q.1 ∈ Ioo 0 p.1 then
          ENNReal.ofReal (orderedWaveKernel R points q) *
            ENNReal.ofReal (waveKernel R (p.1-q.1) (p.2-q.2)) else 0 := by
      have hs : e.symm (q, points) = Fin.snoc (α := fun _ => ℝ × ℝ) points q := by
        simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk,
          Fin.insertNth_last']
      simp only [F, hs, orderedWaveKernel_succ, Fin.snoc_last, Fin.init_snoc, Set.mem_Ioo]
      split <;> simp [ENNReal.ofReal_mul (orderedWaveKernel_nonneg hR _ _)]
    have hinner (q : ℝ × ℝ) :
        (∫⁻ points, F (q, points) ∂orderedChainMeasure S n) =
          if q.1 ∈ Ioo 0 p.1 then
            ENNReal.ofReal (q.1 ^ (2*n) / ((2*n).factorial : ℝ)) *
              ENNReal.ofReal (waveKernel R (p.1-q.1) (p.2-q.2)) else 0 := by
      simp_rw [hlast]
      by_cases hq : q.1 ∈ Ioo 0 p.1
      · simp_rw [ite_eq_left hq]
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, ih q hq.1.le]
        exact Ioo_subset_Ioo_right hq.2.le |>.trans hsub
      · simp [hq]
    rw [show (fun q => ∫⁻ points, F (q, points) ∂orderedChainMeasure S n) =
        (fun q => if q.1 ∈ Ioo 0 p.1 then
          ENNReal.ofReal (q.1 ^ (2*n) / ((2*n).factorial : ℝ)) *
            ENNReal.ofReal (waveKernel R (p.1-q.1) (p.2-q.2)) else 0) from funext hinner]
    rw [show m = ((volume : Measure ℝ).restrict S).prod volume from rfl,
      lintegral_prod]
    rotate_left
    · apply Measurable.aemeasurable
      exact Measurable.ite (measurable_fst measurableSet_Ioo)
        (((measurable_fst.pow_const _).div_const _).ennreal_ofReal.mul
        (((measurable_waveKernel R).comp
          ((measurable_const.sub measurable_fst).prodMk
            (measurable_const.sub measurable_snd))).ennreal_ofReal))
        measurable_const
    have hspace (s : ℝ) :
        (∫⁻ y : ℝ, if (s,y).1 ∈ Ioo 0 p.1 then
          ENNReal.ofReal ((s,y).1 ^ (2*n) / ((2*n).factorial : ℝ)) *
            ENNReal.ofReal (waveKernel R (p.1-(s,y).1) (p.2-(s,y).2)) else 0) =
          (Ioo 0 p.1).indicator (fun s => ENNReal.ofReal
            (s ^ (2*n) / ((2*n).factorial : ℝ) * (p.1-s))) s := by
      by_cases hs : s ∈ Ioo 0 p.1
      · simp only [ite_eq_left hs, Set.indicator_of_mem hs]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          waveKernel_lintegral_space hR (sub_nonneg.2 hs.2.le),
          ENNReal.ofReal_mul (by have := hs.1.le; positivity)]
      · simp [hs]
    simp_rw [hspace]
    rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_left.mpr hsub, orderedWave_time_lintegral _ ht]
    rfl

/-- The ordered chain has finite Bochner integral on its natural time domain. -/
theorem orderedWaveKernel_integrable {R : ℝ} (hR : 0 < R) {S : Set ℝ}
    (n : ℕ) (p : ℝ × ℝ) (ht : 0 ≤ p.1) (hsub : Ioo 0 p.1 ⊆ S) :
    Integrable (fun points => orderedWaveKernel R points p) (orderedChainMeasure S n) := by
  have hm : Measurable (fun points => orderedWaveKernel R points p) :=
    (measurable_orderedWaveKernel n R).comp (measurable_id.prodMk measurable_const)
  refine ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal ?_).2 ?_⟩
  · exact Filter.Eventually.of_forall fun points => orderedWaveKernel_nonneg hR points p
  · rw [orderedWaveKernel_lintegral hR n p ht hsub]
    exact ENNReal.ofReal_lt_top

/-- The real mass of an ordered chain is t^(2n)/(2n)!, with no spatial or
wave-speed prefactor. -/
theorem orderedWaveKernel_integral {R : ℝ} (hR : 0 < R) {S : Set ℝ}
    (n : ℕ) (p : ℝ × ℝ) (ht : 0 ≤ p.1) (hsub : Ioo 0 p.1 ⊆ S) :
    (∫ points, orderedWaveKernel R points p ∂orderedChainMeasure S n) =
      p.1 ^ (2 * n) / ((2 * n).factorial : ℝ) := by
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun points => orderedWaveKernel_nonneg hR points p)
    (orderedWaveKernel_integrable hR n p ht hsub).aestronglyMeasurable,
    orderedWaveKernel_lintegral hR n p ht hsub, ENNReal.toReal_ofReal (by positivity)]

end SWEColored
