module

public import SWEExactMomentsR6.DeterministicWaveLocalization
import Mathlib.Tactic

/-!
Unqualified numbered references are to the deterministic wave note, arXiv:2611.38873v1.
-/

@[expose] public section
set_option autoImplicit false

open MeasureTheory Set SWER6Amplitude

namespace SWEColored

private abbrev Point := ℝ × ℝ
private abbrev Chain (n : ℕ) := Fin n → Point

/-- At degree zero the free term is evaluated at the observation.
At positive degree it is evaluated at the earliest vertex. -/
def freeTermAlongChain (F : ℝ × ℝ → ℝ) {n : ℕ}
    (points : Fin n → ℝ × ℝ) (endpoint : ℝ × ℝ) : ℝ :=
  match n with
  | 0 => F endpoint
  | _n+1 => F (points 0)

private theorem freeTermAlongChain_snoc (F : Point → ℝ) {n : ℕ}
    (points : Chain n) (q z : Point) :
    freeTermAlongChain F (Fin.snoc (α := fun _ => Point) points q) z =
      freeTermAlongChain F points q := by
  cases n with
  | zero =>
    have hzero : (0 : Fin (0+1)) = Fin.last 0 := by decide
    simp only [freeTermAlongChain, hzero, Fin.snoc_last]
  | succ n =>
    change F (Fin.snoc (α := fun _ => Point) points q (0 : Fin (n+2))) = F (points 0)
    rw [show (0 : Fin (n+2)) = (0 : Fin (n+1)).castSucc from rfl, Fin.snoc_castSucc]

private theorem measurable_freeTermAlongChain {n : ℕ} {F : Point → ℝ}
    (hf : Measurable F) :
    Measurable (fun p : Chain n × Point => freeTermAlongChain F p.1 p.2) := by
  cases n with
  | zero => exact hf.comp measurable_snd
  | succ n => exact hf.comp ((measurable_pi_apply 0).comp measurable_fst)

/-- The degree-n ordered coefficient for an arbitrary free term.
The speed prefactor is kept separate. -/
noncomputable def freeWaveCoefficient (R : ℝ) (V F : UnitTime → ℝ → ℝ)
    (n : ℕ) (t : UnitTime) (x : ℝ) : ℝ :=
  ∫ points, orderedWaveKernel R points (t.val,x) *
    (∏ j : Fin n, extendUnitPotential V (points j)) *
    freeTermAlongChain (extendUnitPotential F) points (t.val,x) ∂
      orderedChainMeasure (Icc 0 1) n

private theorem abs_extendUnitPotential_le (V : UnitTime → ℝ → ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ t x, |V t x| ≤ B) (q : Point) :
    |extendUnitPotential V q| ≤ B := by
  by_cases hq : q.1 ∈ Icc (0 : ℝ) 1
  · simpa only [extendUnitPotential, dite_eq_left hq] using hb ⟨q.1,hq⟩ q.2
  · simpa only [extendUnitPotential, dite_eq_right hq, abs_zero] using hB

private theorem measurable_freeCoefficientIntegrand {n : ℕ} (R : ℝ)
    {V F : UnitTime → ℝ → ℝ}
    (hV : Measurable (fun q : UnitTime × ℝ => V q.1 q.2))
    (hF : Measurable (fun q : UnitTime × ℝ => F q.1 q.2)) :
    Measurable (fun p : Chain n × Point => orderedWaveKernel R p.1 p.2 *
      (∏ j : Fin n, extendUnitPotential V (p.1 j)) *
      freeTermAlongChain (extendUnitPotential F) p.1 p.2) := by
  have hprod : Measurable (fun p : Chain n × Point =>
      ∏ j : Fin n, extendUnitPotential V (p.1 j)) :=
    Finset.measurable_prod _ fun j _ => (measurable_extendUnitPotential hV).comp
      ((measurable_pi_apply j).comp measurable_fst)
  exact ((measurable_orderedWaveKernel n R).mul hprod).mul
    (measurable_freeTermAlongChain (measurable_extendUnitPotential hF))

/-- The Picard coefficients are jointly measurable in the observation. -/
theorem measurable_freeWaveCoefficient (n : ℕ) (R : ℝ) {V F : UnitTime → ℝ → ℝ}
    (hV : Measurable (fun q : UnitTime × ℝ => V q.1 q.2))
    (hF : Measurable (fun q : UnitTime × ℝ => F q.1 q.2)) :
    Measurable (fun q : UnitTime × ℝ => freeWaveCoefficient R V F n q.1 q.2) := by
  have : SigmaFinite (orderedChainMeasure (Icc 0 1) n) := by
    unfold orderedChainMeasure
    infer_instance
  have hbase := (measurable_freeCoefficientIntegrand (n := n) R hV hF).stronglyMeasurable.integral_prod_left'
    (μ := orderedChainMeasure (Icc 0 1) n)
  exact hbase.measurable.comp (continuous_subtype_val.measurable.prodMap measurable_id)

/-- The exact factorial bound in Lemma 2.2, with a bounded free term. -/
theorem freeWaveCoefficient_bound {R : ℝ} (hR : 0 < R)
    (V F : UnitTime → ℝ → ℝ) {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hV : Measurable (fun q : UnitTime × ℝ => V q.1 q.2))
    (hF : Measurable (fun q : UnitTime × ℝ => F q.1 q.2))
    (hb : ∀ s y, |V s y| ≤ B) (hc : ∀ s y, |F s y| ≤ C)
    (n : ℕ) (t : UnitTime) (x : ℝ) :
    Integrable (fun points => orderedWaveKernel R points (t.val,x) *
      (∏ j : Fin n, extendUnitPotential V (points j)) *
      freeTermAlongChain (extendUnitPotential F) points (t.val,x))
      (orderedChainMeasure (Icc 0 1) n) ∧
    |freeWaveCoefficient R V F n t x| ≤
      C * B^n * (t.val^(2*n) / ((2*n).factorial : ℝ)) := by
  have ht : Ioo 0 t.val ⊆ Icc (0 : ℝ) 1 :=
    fun _ h => ⟨h.1.le, h.2.le.trans t.property.2⟩
  have hk := orderedWaveKernel_integrable hR n (t.val,x) t.property.1 ht
  let f (p : Chain n) := orderedWaveKernel R p (t.val,x) *
    (∏ j, extendUnitPotential V (p j)) * freeTermAlongChain (extendUnitPotential F) p (t.val,x)
  have hm : Measurable f :=
    (measurable_freeCoefficientIntegrand (n := n) R hV hF).comp
      (measurable_id.prodMk measurable_const)
  have hdom (points : Chain n) : ‖f points‖ ≤
      C * B^n * orderedWaveKernel R points (t.val,x) := by
    have hfree : |freeTermAlongChain (extendUnitPotential F) points (t.val,x)| ≤ C := by
      cases n with
      | zero => exact abs_extendUnitPotential_le F hC hc (t.val,x)
      | succ n => exact abs_extendUnitPotential_le F hC hc (points 0)
    have hpot : (∏ j, |extendUnitPotential V (points j)|) ≤ B^n := by
      calc
        _ ≤ ∏ _j : Fin n, B :=
          Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun j _ => abs_extendUnitPotential_le V hB hb (points j))
        _ = _ := Fin.prod_const _ _
    change ‖orderedWaveKernel R points (t.val,x) * (∏ j, extendUnitPotential V (points j)) *
      freeTermAlongChain (extendUnitPotential F) points (t.val,x)‖ ≤ _
    simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (orderedWaveKernel_nonneg hR _ _),
      Finset.abs_prod]
    calc
      _ ≤ (orderedWaveKernel R points (t.val,x) * B^n) * C :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpot (orderedWaveKernel_nonneg hR _ _))
          hfree (abs_nonneg _) (mul_nonneg (orderedWaveKernel_nonneg hR _ _) (pow_nonneg hB _))
      _ = _ := by ring
  have hi := (hk.const_mul (C * B^n)).mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall hdom)
  refine ⟨hi, ?_⟩
  change |∫ points, f points ∂orderedChainMeasure (Icc 0 1) n| ≤ _
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hh := integral_mono hi.norm (hk.const_mul (C * B^n)) hdom
  rwa [integral_const_mul, orderedWaveKernel_integral hR n (t.val,x) t.property.1 ht] at hh

/-- One unscaled application of the Duhamel integral on the unit time box. -/
noncomputable def waveDuhamelStep (R : ℝ) (V F : UnitTime → ℝ → ℝ)
    (t : UnitTime) (x : ℝ) : ℝ :=
  ∫ q : ℝ × ℝ, if q.1 ∈ Ioo 0 t.val then
    waveKernel R (t.val-q.1) (x-q.2) * extendUnitPotential V q * extendUnitPotential F q
    else 0 ∂((volume : Measure ℝ).restrict (Icc 0 1)).prod volume

/-- The same Duhamel operator as a set integral over 0 < s < t,
with no extra cutoff in space. -/
theorem waveDuhamelStep_eq_setIntegral (R : ℝ) (V F : UnitTime → ℝ → ℝ)
    (t : UnitTime) (x : ℝ) :
    waveDuhamelStep R V F t x =
      ∫ q in (Ioo 0 t.val) ×ˢ (univ : Set ℝ),
        waveKernel R (t.val-q.1) (x-q.2) * extendUnitPotential V q * extendUnitPotential F q
        ∂(volume : Measure ℝ).prod volume := by
  let s : Set (ℝ × ℝ) := (Ioo 0 t.val) ×ˢ univ
  let f (q : ℝ × ℝ) :=
    waveKernel R (t.val-q.1) (x-q.2) * extendUnitPotential V q * extendUnitPotential F q
  have hs : MeasurableSet s := measurableSet_Ioo.prod MeasurableSet.univ
  have he (q : ℝ × ℝ) : (if q.1 ∈ Ioo 0 t.val then f q else 0) = s.indicator f q := by
    simp [s, indicator_apply]
  unfold waveDuhamelStep
  change (∫ q, (if q.1 ∈ Ioo 0 t.val then f q else 0)
      ∂((volume : Measure ℝ).restrict (Icc 0 1)).prod volume) =
    ∫ q in s, f q ∂(volume : Measure ℝ).prod volume
  simp_rw [he]
  rw [integral_indicator hs]
  unfold s
  rw [← Measure.prod_restrict, Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.mpr (show Ioo (0 : ℝ) t.val ⊆ Icc 0 1 from
      fun _ h => ⟨h.1.le, h.2.le.trans t.property.2⟩)]
  rw [Measure.prod_restrict]

/-- Extracting the last vertex gives one genuine Picard step, with the
preceding coefficient evaluated at that vertex. -/
theorem freeWaveCoefficient_succ {R : ℝ} (hR : 0 < R)
    (V F : UnitTime → ℝ → ℝ) {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hV : Measurable (fun q : UnitTime × ℝ => V q.1 q.2))
    (hF : Measurable (fun q : UnitTime × ℝ => F q.1 q.2))
    (hb : ∀ s y, |V s y| ≤ B) (hc : ∀ s y, |F s y| ≤ C)
    (n : ℕ) (t : UnitTime) (x : ℝ) :
    freeWaveCoefficient R V F (n+1) t x =
      waveDuhamelStep R V (freeWaveCoefficient R V F n) t x := by
  let μ : Measure Point := ((volume : Measure ℝ).restrict (Icc 0 1)).prod volume
  let μn := orderedChainMeasure (Icc 0 1) n
  have : SigmaFinite μn := by unfold μn orderedChainMeasure; infer_instance
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Point) (Fin.last n)
  have hmp : MeasurePreserving e (orderedChainMeasure (Icc 0 1) (n+1)) (μ.prod μn) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) (Fin.last n)
  let K (m : ℕ) (points : Chain m) (q : Point) :=
    orderedWaveKernel R points q * (∏ j, extendUnitPotential V (points j)) *
      freeTermAlongChain (extendUnitPotential F) points q
  let f (points : Chain (n+1)) := K (n+1) points (t.val,x)
  let g (p : Point × Chain n) := f (e.symm p)
  have hI : Integrable f (orderedChainMeasure (Icc 0 1) (n+1)) :=
    (freeWaveCoefficient_bound hR V F hB hC hV hF hb hc (n+1) t x).1
  have hm := hmp.symm e
  have hG : Integrable g (μ.prod μn) := (hm.integrable_comp_emb e.symm.measurableEmbedding).2 hI
  change (∫ ps, f ps ∂orderedChainMeasure (Icc 0 1) (n+1)) = _
  rw [← hm.integral_comp e.symm.measurableEmbedding f, integral_prod g hG]
  change (∫ q, ∫ ps, g (q,ps) ∂μn ∂μ) = _
  unfold waveDuhamelStep
  apply integral_congr_ae
  filter_upwards with q
  have hg (ps : Chain n) : g (q,ps) =
      if q.1 ∈ Ioo 0 t.val then
        K n ps q * (waveKernel R (t.val-q.1) (x-q.2) * extendUnitPotential V q)
      else 0 := by
    have he : e.symm (q,ps) = Fin.snoc (α := fun _ => Point) ps q := by
      simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk,
        Fin.insertNth_last']
    simp only [g, f, K, he, orderedWaveKernel_succ, Fin.snoc_last, Fin.init_snoc,
      Fin.prod_univ_castSucc, Fin.snoc_castSucc, freeTermAlongChain_snoc, mem_Ioo]
    split
    · ring
    · simp
  simp_rw [hg]
  by_cases hq : q.1 ∈ Ioo 0 t.val
  · simp only [ite_eq_left hq]
    rw [integral_mul_const]
    have hs : q.1 ∈ Icc (0 : ℝ) 1 := ⟨hq.1.le, hq.2.le.trans t.property.2⟩
    rw [extendUnitPotential, dite_eq_left hs]
    have hk : (∫ ps, K n ps q ∂μn) = freeWaveCoefficient R V F n ⟨q.1,hs⟩ q.2 := rfl
    rw [hk, show extendUnitPotential (freeWaveCoefficient R V F n) q =
      freeWaveCoefficient R V F n ⟨q.1,hs⟩ q.2 by
        simp only [extendUnitPotential, dite_eq_left hs]]
    ring
  · simp [hq]

/-- Degree zero is the free term at the observation. -/
theorem freeWaveCoefficient_zero (R : ℝ) (V F : UnitTime → ℝ → ℝ) (t : UnitTime) (x : ℝ) :
    freeWaveCoefficient R V F 0 t x = F t x := by
  simp [freeWaveCoefficient, orderedWaveKernel, freeTermAlongChain, extendUnitPotential,
    t.property, orderedChainMeasure, Measure.real]

/-- The original unit-data coefficient is the special case of the bounded
free-term formula with free term one, as in (2.2). -/
theorem deterministicWaveCoefficient_eq_free_one {R : ℝ} (hR : 0 < R)
    (V : UnitTime → ℝ → ℝ) (n : ℕ) (t : UnitTime) (x : ℝ) :
    deterministicWaveCoefficient R V n t x =
      freeWaveCoefficient R V (fun _ _ => 1) n t x := by
  unfold deterministicWaveCoefficient freeWaveCoefficient
  apply integral_congr_ae
  filter_upwards with points
  have hfree : orderedWaveKernel R points (t.val,x) ≠ 0 →
      freeTermAlongChain (extendUnitPotential (fun _ _ => 1)) points (t.val,x) = 1 := by
    intro h
    cases n with
    | zero => simp [freeTermAlongChain, extendUnitPotential, t.property]
    | succ n =>
      have hh := orderedWaveKernel_backwardCone hR h (0 : Fin (n+1))
      have hs : (points 0).1 ∈ Icc (0 : ℝ) 1 := ⟨hh.1.le, hh.2.1.le.trans t.property.2⟩
      simp only [freeTermAlongChain, extendUnitPotential, dite_eq_left hs]
  by_cases hn : orderedWaveKernel R points (t.val,x) = 0
  · simp [hn]
  · rw [hfree hn, mul_one]

/-- The two endpoint bounds in (2.4) for a measurable nonnegative
potential with uniform bound B. -/
theorem deterministicWaveEndpoint_le_cosh {R : ℝ} (hR : 0 < R)
    (V : UnitTime → ℝ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hV : Measurable (fun q : UnitTime × ℝ => V q.1 q.2))
    (hV0 : ∀ s y, 0 ≤ V s y) (hVB : ∀ s y, V s y ≤ B)
    (t : UnitTime) (x : ℝ) :
    1 ≤ deterministicWaveEndpoint R V t x ∧
      deterministicWaveEndpoint R V t x ≤ Real.cosh (R * Real.sqrt B * t.val) := by
  refine ⟨deterministicWaveEndpoint_one_le hR V t x hV0, ?_⟩
  have hAbs (s : UnitTime) (y : ℝ) : |V s y| ≤ B := by
    simpa only [abs_of_nonneg (hV0 s y)] using hVB s y
  let z := R * Real.sqrt B * t.val
  let f (n : ℕ) : ℝ := z^(2*n) / ((2*n).factorial : ℝ)
  have hz : HasSum f (Real.cosh z) := Real.hasSum_cosh z
  have hShift : HasSum (fun n : ℕ => f (n+1))
      (Real.cosh z - ∑ i ∈ Finset.range 1, f i) :=
    (hasSum_nat_add_iff' 1).mpr hz
  have h0 : (∑ i ∈ Finset.range 1, f i) = 1 := by simp [f]
  have hs := (deterministicWaveSeries_summable hR V B hB hV hAbs t x).of_norm
  unfold deterministicWaveEndpoint
  calc
    _ ≤ 1 + ∑' n : ℕ, f (n+1) := by
      apply add_le_add le_rfl
      exact hs.tsum_le_tsum (fun n => (le_abs_self _).trans
        (deterministicWaveSeries_norm_le hR V B hB hV hAbs t x n)) hShift.summable
    _ = _ := by rw [hShift.tsum_eq, h0]; ring

end SWEColored
