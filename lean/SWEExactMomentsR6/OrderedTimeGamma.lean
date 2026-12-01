module

public import SWEExactMomentsR6.OrderedWaveMass
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Tactic

@[expose] public section
set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace SWEColored

private theorem beta_lintegral_scaled {p q t : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (ht : 0 < t) :
    (∫⁻ s in Ioo 0 t, ENNReal.ofReal (s ^ p * (t-s) ^ q)) =
      ENNReal.ofReal (t ^ (p+q+1) * (Real.Gamma (p+1) * Real.Gamma (q+1) /
        Real.Gamma (p+q+2))) := by
  let f (s : ℝ) := s ^ p * (t-s) ^ q
  have hf : Continuous f :=
    (continuous_id.rpow_const fun _ => Or.inr hp).mul
      ((continuous_const.sub continuous_id).rpow_const fun _ => Or.inr hq)
  have hi : IntegrableOn f (Ioo 0 t) := hf.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hn : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Ioo 0 t)] f :=
    (ae_restrict_mem measurableSet_Ioo).mono fun s hs =>
      mul_nonneg (Real.rpow_nonneg hs.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)
  change (∫⁻ s in Ioo 0 t, ENNReal.ofReal (f s)) = _
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn]
  congr 1
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  have he :
      (∫ s in Ioo 0 t, (f s : ℂ)) =
        ∫ s in Ioo 0 t, (s : ℂ) ^ ((p : ℂ) + 1 - 1) * ((t : ℂ) - s) ^ ((q : ℂ) + 1 - 1) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    simp only [f, Complex.ofReal_mul, add_sub_cancel_right]
    rw [Complex.ofReal_cpow hs.1.le, Complex.ofReal_cpow (sub_nonneg.mpr hs.2.le),
      Complex.ofReal_sub]
  have hp' : 0 < ((p : ℂ) + 1).re := by simp; linarith
  have hq' : 0 < ((q : ℂ) + 1).re := by simp; linarith
  rw [he, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le,
    Complex.betaIntegral_scaled _ _ ht, Complex.betaIntegral_eq_Gamma_mul_div _ _ hp' hq']
  have hsum : ((p : ℂ) + 1) + ((q : ℂ) + 1) = (↑(p+q+2) : ℂ) := by push_cast; ring
  have hexp : ((p : ℂ) + 1) + ((q : ℂ) + 1) - 1 = (↑(p+q+1) : ℂ) := by push_cast; ring
  rw [hexp, hsum, ← Complex.ofReal_cpow ht.le,
    show (p : ℂ) + 1 = (↑(p+1) : ℂ) by push_cast; rfl,
    show (q : ℂ) + 1 = (↑(q+1) : ℂ) by push_cast; rfl]
  simp only [Complex.Gamma_ofReal, Complex.ofReal_mul, Complex.ofReal_div]

/-- Product of time-gap powers on the strictly ordered open time simplex. -/
noncomputable def orderedTimeGapWeight {n : ℕ} (κ : ℝ) (s : Fin n → ℝ) (t : ℝ) : ℝ≥0∞ :=
  ∏ i : Fin n,
    let u := Fin.snoc (α := fun _ => ℝ) s t i.succ
    if 0 < s i ∧ s i < u then ENNReal.ofReal ((u - s i) ^ (κ - 1)) else 0

theorem orderedTimeGapWeight_succ {n : ℕ} (κ : ℝ) (s : Fin (n+1) → ℝ) (t : ℝ) :
    orderedTimeGapWeight κ s t =
      if s (Fin.last n) ∈ Ioo 0 t then
        orderedTimeGapWeight κ (Fin.init s) (s (Fin.last n)) *
          ENNReal.ofReal ((t - s (Fin.last n)) ^ (κ-1))
      else 0 := by
  unfold orderedTimeGapWeight
  rw [Fin.prod_univ_castSucc]
  have he (i : Fin n) :
      Fin.snoc (α := fun _ => ℝ) s t i.castSucc.succ = s i.succ := by
    simp only [Fin.succ_castSucc, Fin.snoc_castSucc]
  simp only [he, Fin.succ_last, Fin.snoc_last, Fin.snoc_init_self, Fin.init, mem_Ioo]
  split <;> simp_all

theorem measurable_orderedTimeGapWeight (n : ℕ) (κ : ℝ) :
    Measurable (fun q : (Fin n → ℝ) × ℝ => orderedTimeGapWeight κ q.1 q.2) := by
  unfold orderedTimeGapWeight
  apply Finset.measurable_prod
  intro i _
  have hs : Measurable (fun q : (Fin n → ℝ) × ℝ => q.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  have hu : Measurable (fun q : (Fin n → ℝ) × ℝ =>
      Fin.snoc (α := fun _ => ℝ) q.1 q.2 i.succ) := by
    refine Fin.lastCases (motive := fun j => Measurable (fun q : (Fin n → ℝ) × ℝ =>
      Fin.snoc (α := fun _ => ℝ) q.1 q.2 j)) ?_ (fun j => ?_) i.succ
    · simpa only [Fin.snoc_last] using measurable_snd
    · simpa only [Fin.snoc_castSucc, Function.comp_def] using
        (measurable_pi_apply j).comp measurable_fst
  exact Measurable.ite ((measurableSet_lt measurable_const hs).inter (measurableSet_lt hs hu))
    (((hu.sub hs).pow_const _).ennreal_ofReal) measurable_const

/-- The integral of the ordered time-gap powers is the Dirichlet
simplex integral. The ambient time set may be any set containing (0,t). -/
theorem orderedTimeGapWeight_lintegral {κ : ℝ} (hκ : 1 ≤ κ) {S : Set ℝ}
    (n : ℕ) {t : ℝ} (ht : 0 < t) (hS : Ioo 0 t ⊆ S) :
    (∫⁻ s, orderedTimeGapWeight κ s t ∂Measure.pi (fun _ : Fin n => volume.restrict S)) =
      ENNReal.ofReal ((Real.Gamma κ)^n * t ^ (κ * (n : ℝ)) /
        Real.Gamma (κ * (n : ℝ) + 1)) := by
  classical
  induction n generalizing t with
  | zero => simp [orderedTimeGapWeight]
  | succ n ih =>
    let μ : Measure ℝ := volume.restrict S
    let μn := Measure.pi (fun _ : Fin n => μ)
    have : SigmaFinite μn := by dsimp [μn, μ]; infer_instance
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) (Fin.last n)
    have hmp : MeasurePreserving e (Measure.pi (fun _ : Fin (n+1) => μ)) (μ.prod μn) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) (Fin.last n)
    let F (r : ℝ × (Fin n → ℝ)) := orderedTimeGapWeight κ (e.symm r) t
    have hF : Measurable F :=
      (measurable_orderedTimeGapWeight (n+1) κ).comp (e.symm.measurable.prodMk measurable_const)
    have he : (fun s => F (e s)) = fun s => orderedTimeGapWeight κ s t := by
      funext s
      simp [F]
    rw [← he, hmp.lintegral_comp hF, lintegral_prod _ hF.aemeasurable]
    let p := κ * (n : ℝ)
    let C := (Real.Gamma κ)^n / Real.Gamma (p+1)
    have hκp : 0 < κ := zero_lt_one.trans_le hκ
    have hp : 0 ≤ p := by dsimp [p]; positivity
    have hC : 0 ≤ C := by
      exact div_nonneg (pow_nonneg (Real.Gamma_pos_of_pos hκp).le _) (Real.Gamma_pos_of_pos (by linarith)).le
    have hinner (r : ℝ) :
        (∫⁻ s, F (r, s) ∂μn) =
          (Ioo 0 t).indicator (fun s => ENNReal.ofReal (C * (s ^ p * (t-s) ^ (κ-1)))) r := by
      have hexp (s : Fin n → ℝ) :
          F (r, s) = if r ∈ Ioo 0 t then
            orderedTimeGapWeight κ s r * ENNReal.ofReal ((t-r) ^ (κ-1)) else 0 := by
        have hs : e.symm (r,s) = Fin.snoc (α := fun _ => ℝ) s r := by
          simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
            Equiv.coe_fn_mk, Fin.insertNth_last']
        simp only [F, hs, orderedTimeGapWeight_succ, Fin.snoc_last, Fin.init_snoc]
      simp_rw [hexp]
      by_cases hr : r ∈ Ioo 0 t
      · simp only [ite_eq_left hr, indicator_of_mem hr]
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
          ih hr.1 ((Ioo_subset_Ioo_right hr.2.le).trans hS),
          ← ENNReal.ofReal_mul (div_nonneg
            (mul_nonneg (pow_nonneg (Real.Gamma_pos_of_pos hκp).le _)
              (Real.rpow_nonneg hr.1.le _)) (Real.Gamma_pos_of_pos (by linarith)).le)]
        congr 1
        dsimp [C, p]
        ring
      · simp [hr]
    simp_rw [hinner]
    rw [lintegral_indicator measurableSet_Ioo]
    rw [show μ = volume.restrict S from rfl, Measure.restrict_restrict measurableSet_Ioo]
    change (∫⁻ r in Ioo 0 t ∩ S, ENNReal.ofReal (C * (r ^ p * (t-r) ^ (κ-1)))) = _
    rw [inter_eq_left.mpr hS]
    have hweight (r : ℝ) : ENNReal.ofReal (C * (r ^ p * (t-r) ^ (κ-1))) =
        ENNReal.ofReal C * ENNReal.ofReal (r ^ p * (t-r) ^ (κ-1)) :=
      ENNReal.ofReal_mul hC
    simp_rw [hweight]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      beta_lintegral_scaled hp (sub_nonneg.mpr hκ) ht, ← ENNReal.ofReal_mul hC]
    congr 1
    have h₁ : p + (κ-1) + 1 = κ * (↑(n+1) : ℝ) := by
      dsimp [p]
      push_cast
      ring
    have h₂ : p + (κ-1) + 2 = κ * (↑(n+1) : ℝ) + 1 := by linarith
    rw [h₁, h₂, sub_add_cancel, pow_succ]
    dsimp [C]
    have hg : Real.Gamma (p+1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    field_simp

end SWEColored
