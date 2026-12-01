module

public import SWEExactMomentsR6.WaveRoughBound
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.Tactic

@[expose] public section
set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace SWEColored

theorem measurable_roughRieszFactor (a : ℝ) : Measurable (roughRieszFactor a) := by
  unfold roughRieszFactor
  split
  · exact measurable_const
  · exact measurable_covarianceScaleIntegral _ _

private theorem lintegral_rpow_Ioo_zero {a L : ℝ} (ha : a < 1) (hL : 0 < L) :
    (∫⁻ y in Ioo 0 L, ENNReal.ofReal (y ^ (-a))) =
      ENNReal.ofReal (L ^ (1-a) / (1-a)) := by
  have hi : IntegrableOn (fun y : ℝ => y ^ (-a)) (Ioo 0 L) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff hL).2 (by linarith)
  have hn : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Ioo 0 L)] (fun y : ℝ => y ^ (-a)) :=
    (ae_restrict_mem measurableSet_Ioo).mono fun y hy => Real.rpow_nonneg hy.1.le _
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn]
  congr 1
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hL.le,
    integral_rpow (Or.inl (by linarith))]
  rw [Real.zero_rpow (by linarith : -a + 1 ≠ 0), sub_zero, neg_add_eq_sub]

/-- A bound uniform in the displacement and in the location of the interval.
The interval length is the only spatial scale in the bound. -/
theorem lintegral_roughRieszFactor_interval_le {a u v : ℝ} (ha : a ∈ Ico (0 : ℝ) 1)
    (huv : u < v) (x : ℝ) :
    (∫⁻ y in Icc u v, roughRieszFactor a (x-y)) ≤
      ENNReal.ofReal ((2/(1-a)+1) * (v-u) ^ (1-a)) := by
  let L := v-u
  have hL : 0 < L := sub_pos.mpr huv
  let g := (Ioo 0 L).indicator (fun y : ℝ => ENNReal.ofReal (y ^ (-a)))
  have hg : Measurable g := (measurable_id.pow_const _).ennreal_ofReal.indicator measurableSet_Ioo
  have hge :
      (∫⁻ y, g y) = ENNReal.ofReal (L ^ (1-a) / (1-a)) := by
    rw [show g = _ from rfl, lintegral_indicator measurableSet_Ioo, lintegral_rpow_Ioo_zero ha.2 hL]
  have hν : ∀ᵐ y ∂(volume : Measure ℝ).restrict (Icc u v), y ≠ x := by
    apply ae_restrict_of_ae
    rw [ae_iff]
    simp
  have hpoint : ∀ᵐ y ∂(volume : Measure ℝ).restrict (Icc u v),
      roughRieszFactor a (x-y) ≤ g (x-y) + g (y-x) + ENNReal.ofReal (L ^ (-a)) := by
    filter_upwards [hν] with y hy
    rw [roughRieszFactor_eq_rpow ha.1 (sub_ne_zero.mpr hy.symm)]
    by_cases hnear : |x-y| < L
    · rcases lt_or_gt_of_ne hy with h | h
      · have hz : 0 < x-y := sub_pos.mpr h
        have hm : x-y ∈ Ioo 0 L := ⟨hz, by simpa [abs_of_pos hz] using hnear⟩
        rw [abs_of_pos hz, show g (x-y) = ENNReal.ofReal ((x-y) ^ (-a)) from indicator_of_mem hm _]
        exact le_self_add.trans le_self_add
      · have hz : 0 < y-x := sub_pos.mpr h
        have hab : |x-y| = y-x := abs_sub_comm x y |>.trans (abs_of_pos hz)
        have hm : y-x ∈ Ioo 0 L := ⟨hz, hab ▸ hnear⟩
        rw [hab, show g (y-x) = ENNReal.ofReal ((y-x) ^ (-a)) from indicator_of_mem hm _]
        exact (le_add_left le_rfl : ENNReal.ofReal ((y-x)^(-a)) ≤
          g (x-y) + ENNReal.ofReal ((y-x)^(-a))).trans le_self_add
    · calc
        ENNReal.ofReal (|x-y| ^ (-a)) ≤ ENNReal.ofReal (L ^ (-a)) :=
          ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hL (le_of_not_gt hnear) (neg_nonpos.mpr ha.1))
        _ ≤ _ := le_add_left le_rfl
  refine (lintegral_mono_ae hpoint).trans ?_
  have hmeas₁ : Measurable (fun y => g (x-y)) := hg.comp (measurable_const.sub measurable_id)
  have hmeas₂ : Measurable (fun y => g (y-x)) := hg.comp (measurable_id.sub measurable_const)
  have hmeas : Measurable (fun y => g (x-y) + g (y-x)) := hmeas₁.add hmeas₂
  rw [lintegral_add_left hmeas, lintegral_add_left hmeas₁, lintegral_const,
    Measure.restrict_apply_univ, Real.volume_Icc]
  have hpos : (∫⁻ y in Icc u v, g (x-y)) ≤ ENNReal.ofReal (L ^ (1-a) / (1-a)) := by
    calc
      _ ≤ ∫⁻ y, g (x-y) := lintegral_mono' Measure.restrict_le_self le_rfl
      _ = _ := by rw [lintegral_sub_left_eq_self, hge]
  have hneg : (∫⁻ y in Icc u v, g (y-x)) ≤ ENNReal.ofReal (L ^ (1-a) / (1-a)) := by
    calc
      _ ≤ ∫⁻ y, g (y-x) := lintegral_mono' Measure.restrict_le_self le_rfl
      _ = _ := by rw [lintegral_sub_right_eq_self, hge]
  have hd : 0 ≤ L ^ (1-a) / (1-a) :=
    div_nonneg (Real.rpow_nonneg hL.le _) (by linarith [ha.2])
  refine (add_le_add (add_le_add hpos hneg) le_rfl).trans_eq ?_
  change ENNReal.ofReal (L ^ (1-a) / (1-a)) + ENNReal.ofReal (L ^ (1-a) / (1-a)) +
    ENNReal.ofReal (L ^ (-a)) * ENNReal.ofReal L = _
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hL.le _), ← ENNReal.ofReal_add hd hd,
    ← ENNReal.ofReal_add (add_nonneg hd hd) (mul_nonneg (Real.rpow_nonneg hL.le _) hL.le),
    show L ^ (-a) * L = L ^ (1-a) by
      calc
        _ = L ^ (-a) * L ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = L ^ (1-a) := by rw [← Real.rpow_add hL, neg_add_eq_sub]]
  congr 1
  ring

/-- A uniform spatial constant for the paired cone steps in (5.11). -/
noncomputable def roughSpatialConstant (a : ℝ) : ℝ :=
  (2/(1-a)+1) * (2 : ℝ) ^ (1-a) / 2

theorem roughSpatialConstant_pos {a : ℝ} (ha : a < 1) : 0 < roughSpatialConstant a := by
  have h : 0 < 1-a := sub_pos.mpr ha
  unfold roughSpatialConstant
  positivity

private theorem lintegral_waveKernel_roughRieszFactor_le {a R s : ℝ}
    (ha : a ∈ Ico (0 : ℝ) 1) (hR : 0 < R) (hs : 0 < s) (x z : ℝ) :
    (∫⁻ y : ℝ, ENNReal.ofReal (SWER6Amplitude.waveKernel R s (z-y)) *
      roughRieszFactor a (x-y)) ≤
      ENNReal.ofReal (roughSpatialConstant a * R ^ (-a) * s ^ (1-a)) := by
  let u := z-R*s
  let v := z+R*s
  let c := ENNReal.ofReal (1 / (2*R))
  have huv : u < v := by dsimp [u,v]; nlinarith
  have hwindow (y : ℝ) : |z-y| < R*s ↔ y ∈ Ioo u v := by
    rw [abs_lt]
    change _ ↔ z-R*s < y ∧ y < z+R*s
    constructor <;> intro h <;> exact ⟨by linarith [h.1,h.2], by linarith [h.1,h.2]⟩
  have he (y : ℝ) : ENNReal.ofReal (SWER6Amplitude.waveKernel R s (z-y)) *
      roughRieszFactor a (x-y) =
        (Ioo u v).indicator (fun y => c * roughRieszFactor a (x-y)) y := by
    by_cases hy : y ∈ Ioo u v
    · simp only [SWER6Amplitude.waveKernel, ite_eq_left ((hwindow y).mpr hy), indicator_of_mem hy, c]
    · simp only [SWER6Amplitude.waveKernel, ite_eq_right (mt (hwindow y).mp hy),
        indicator_of_notMem hy, ENNReal.ofReal_zero, zero_mul]
  simp_rw [he]
  rw [lintegral_indicator measurableSet_Ioo, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul' le_rfl ((lintegral_mono_set Ioo_subset_Icc_self).trans
    (lintegral_roughRieszFactor_interval_le ha huv x))).trans_eq ?_
  have hvu : v-u = (2 : ℝ) * (R*s) := by dsimp [v,u]; ring
  have hscale : R ^ (1-a) = R ^ (-a) * R := by
    calc
      _ = R ^ (-a+1) := by rw [neg_add_eq_sub]
      _ = _ := by rw [Real.rpow_add hR, Real.rpow_one]
  rw [← ENNReal.ofReal_mul (by positivity), hvu,
    Real.mul_rpow (by norm_num) (mul_nonneg hR.le hs.le),
    Real.mul_rpow hR.le hs.le, hscale, roughSpatialConstant]
  congr 1
  field_simp

/-- One pair of spatial cone steps with the same positive time gap has a
uniform Riesz pairing bound of order R^(−a) s^(2−a), including a = 0. -/
theorem lintegral_waveKernel_pair_roughRieszFactor_le {a R s : ℝ}
    (ha : a ∈ Ico (0 : ℝ) 1) (hR : 0 < R) (hs : 0 < s) (x z : ℝ) :
    (∫⁻ p : ℝ × ℝ, ENNReal.ofReal (SWER6Amplitude.waveKernel R s (x-p.1)) *
        ENNReal.ofReal (SWER6Amplitude.waveKernel R s (z-p.2)) *
        roughRieszFactor a (p.1-p.2) ∂(volume : Measure ℝ).prod volume) ≤
      ENNReal.ofReal (roughSpatialConstant a * R ^ (-a) * s ^ (2-a)) := by
  have hkernel : Measurable (fun y : ℝ => ENNReal.ofReal (SWER6Amplitude.waveKernel R s y)) :=
    ((measurable_waveKernel R).comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  have h :
      Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (SWER6Amplitude.waveKernel R s (x-p.1)) *
        (ENNReal.ofReal (SWER6Amplitude.waveKernel R s (z-p.2)) *
          roughRieszFactor a (p.1-p.2))) :=
    (hkernel.comp (measurable_const.sub measurable_fst)).mul
      ((hkernel.comp (measurable_const.sub measurable_snd)).mul
        ((measurable_roughRieszFactor a).comp (measurable_fst.sub measurable_snd)))
  simp_rw [mul_assoc]
  rw [lintegral_prod _ h.aemeasurable]
  let C := roughSpatialConstant a * R ^ (-a) * s ^ (1-a)
  calc
    _ ≤ ∫⁻ y : ℝ, ENNReal.ofReal (SWER6Amplitude.waveKernel R s (x-y)) * ENNReal.ofReal C := by
      apply lintegral_mono
      intro y
      change (∫⁻ u : ℝ, ENNReal.ofReal (SWER6Amplitude.waveKernel R s (x-y)) *
        (ENNReal.ofReal (SWER6Amplitude.waveKernel R s (z-u)) * roughRieszFactor a (y-u))) ≤ _
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul' le_rfl (lintegral_waveKernel_roughRieszFactor_le ha hR hs y z)
    _ = _ := by
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
        waveKernel_lintegral_space hR hs.le, ← ENNReal.ofReal_mul hs.le]
      have hp : s * s ^ (1-a) = s ^ (2-a) := by
        calc
          _ = s ^ (1-a) * s ^ (1 : ℝ) := by rw [Real.rpow_one, mul_comm]
          _ = _ := by rw [← Real.rpow_add hs]; congr 1; ring
      congr 1
      dsimp [C]
      rw [← hp]
      ring

/-- The product of the two cone factors and the spatial covariance. -/
noncomputable def pairedConeStep (a R s : ℝ) (p q : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (SWER6Amplitude.waveKernel R s (q.1-p.1)) *
    ENNReal.ofReal (SWER6Amplitude.waveKernel R s (q.2-p.2)) * roughRieszFactor a (p.1-p.2)

/-- The spatial integrand for two chains with the same consecutive time gaps. -/
noncomputable def pairedConeChainWeight {n : ℕ} (a R : ℝ)
    (gaps : Fin n → ℝ) (points : Fin n → ℝ × ℝ) (endpoint : ℝ × ℝ) : ℝ≥0∞ :=
  ∏ i : Fin n, pairedConeStep a R (gaps i) (points i)
    (Fin.snoc (α := fun _ => ℝ × ℝ) points endpoint i.succ)

private theorem measurable_pairedConeStep (a R s : ℝ) :
    Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => pairedConeStep a R s p.1 p.2) := by
  have h : Measurable (fun y : ℝ => ENNReal.ofReal (SWER6Amplitude.waveKernel R s y)) :=
    ((measurable_waveKernel R).comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  exact ((h.comp (measurable_snd.fst.sub measurable_fst.fst)).mul
    (h.comp (measurable_snd.snd.sub measurable_fst.snd))).mul
    ((measurable_roughRieszFactor a).comp (measurable_fst.fst.sub measurable_fst.snd))

attribute [local irreducible] pairedConeStep in
private theorem measurable_pairedConeChainWeight {n : ℕ} (a R : ℝ)
    (gaps : Fin n → ℝ) (endpoint : ℝ × ℝ) :
    Measurable (fun points => pairedConeChainWeight a R gaps points endpoint) := by
  unfold pairedConeChainWeight
  apply Finset.measurable_prod
  intro i _
  have hnext : Measurable (fun points : Fin n → ℝ × ℝ =>
      Fin.snoc (α := fun _ => ℝ × ℝ) points endpoint i.succ) := by
    refine Fin.lastCases (motive := fun j => Measurable (fun points : Fin n → ℝ × ℝ =>
        Fin.snoc (α := fun _ => ℝ × ℝ) points endpoint j)) ?_ (fun j => ?_) i.succ
    · simpa only [Fin.snoc_last] using measurable_const
    · simpa only [Fin.snoc_castSucc] using measurable_pi_apply j
  exact (measurable_pairedConeStep a R (gaps i)).comp ((measurable_pi_apply i).prodMk hnext)

private theorem pairedConeChainWeight_cons {n : ℕ} (a R : ℝ)
    (g : Fin (n+1) → ℝ) (p : ℝ × ℝ) (ps : Fin n → ℝ × ℝ) (q : ℝ × ℝ) :
    pairedConeChainWeight a R g (Fin.cons p ps) q =
      pairedConeStep a R (g 0) p (Fin.snoc (α := fun _ => ℝ × ℝ) ps q 0) *
        pairedConeChainWeight a R (Fin.tail g) ps q := by
  simp only [pairedConeChainWeight, Fin.prod_univ_succ, ← Fin.cons_snoc_eq_snoc_cons,
    Fin.cons_zero, Fin.cons_succ]
  rfl

private theorem lintegral_pairedConeStep_le {a R s : ℝ}
    (ha : a ∈ Ico (0 : ℝ) 1) (hR : 0 < R) (hs : 0 < s) (q : ℝ × ℝ) :
    (∫⁻ p, pairedConeStep a R s p q ∂(volume : Measure ℝ).prod volume) ≤
      ENNReal.ofReal (roughSpatialConstant a * R ^ (-a) * s ^ (2-a)) :=
  lintegral_waveKernel_pair_roughRieszFactor_le ha hR hs q.1 q.2

attribute [local irreducible] pairedConeStep in
private theorem measurable_pairedConeStep_fixedTarget (a R s : ℝ) (q : ℝ × ℝ) :
    Measurable (fun p : ℝ × ℝ => pairedConeStep a R s p q) := by
  have h : Measurable (fun p : ℝ × ℝ => (p, q)) := measurable_id.prodMk measurable_const
  exact (measurable_pairedConeStep a R s).comp h

attribute [local irreducible] pairedConeStep in
/-- Integrating the spatial coordinates of two chains one pair of vertices
at a time bounds the spatial pairing by the product of the gap estimates. -/
theorem lintegral_pairedConeChainWeight_le {a R : ℝ} (ha : a ∈ Ico (0 : ℝ) 1) (hR : 0 < R)
    {n : ℕ} (g : Fin n → ℝ) (hg : ∀ i, 0 < g i) (q : ℝ × ℝ) :
    (∫⁻ ps, pairedConeChainWeight a R g ps q ∂
      Measure.pi (fun _ : Fin n => (volume : Measure ℝ).prod volume)) ≤
      ∏ i, ENNReal.ofReal (roughSpatialConstant a * R ^ (-a) * (g i) ^ (2-a)) := by
  induction n with
  | zero => simp [pairedConeChainWeight]
  | succ n ih =>
    let μ : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod volume
    let μn := Measure.pi (fun _ : Fin n => μ)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ × ℝ) 0
    have hmp : MeasurePreserving e (Measure.pi (fun _ : Fin (n+1) => μ)) (μ.prod μn) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0
    let F (r : (ℝ × ℝ) × (Fin n → ℝ × ℝ)) :=
      pairedConeChainWeight a R g (e.symm r) q
    have hF : Measurable F := (measurable_pairedConeChainWeight a R g q).comp e.symm.measurable
    have he : (fun ps => F (e ps)) = fun ps => pairedConeChainWeight a R g ps q := by
      funext ps
      simp [F]
    rw [← he, hmp.lintegral_comp hF, lintegral_prod_symm _ hF.aemeasurable]
    let C := ENNReal.ofReal (roughSpatialConstant a * R ^ (-a) * (g 0) ^ (2-a))
    have hf (p : ℝ × ℝ) (ps : Fin n → ℝ × ℝ) :
        F (p, ps) = pairedConeStep a R (g 0) p
            (Fin.snoc (α := fun _ => ℝ × ℝ) ps q 0) *
          pairedConeChainWeight a R (Fin.tail g) ps q := by
      have hs : e.symm (p, ps) = Fin.cons (α := fun _ => ℝ × ℝ) p ps := by
        simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
          Equiv.coe_fn_mk, Fin.insertNth_zero']
      rw [show F (p, ps) = pairedConeChainWeight a R g (e.symm (p, ps)) q from rfl,
        hs, pairedConeChainWeight_cons]
    simp_rw [hf]
    calc
      _ ≤ ∫⁻ ps, C * pairedConeChainWeight a R (Fin.tail g) ps q ∂μn := by
        apply lintegral_mono
        intro ps
        change (∫⁻ p, pairedConeStep a R (g 0) p
            (Fin.snoc (α := fun _ => ℝ × ℝ) ps q 0) *
          pairedConeChainWeight a R (Fin.tail g) ps q ∂μ) ≤ _
        rw [lintegral_mul_const _]
        · exact mul_le_mul' (lintegral_pairedConeStep_le ha hR (hg 0) _) le_rfl
        · exact measurable_pairedConeStep_fixedTarget a R (g 0) _
      _ ≤ _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, Fin.prod_univ_succ]
        exact mul_le_mul' le_rfl (ih (Fin.tail g) (fun i => hg i.succ))

end SWEColored
