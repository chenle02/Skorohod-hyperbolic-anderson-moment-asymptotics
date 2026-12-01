module

public import SWEExactMomentsR6.RieszIntervalBound
public import SWEExactMomentsR6.OrderedFeatureTransport
import Mathlib.Tactic

@[expose] public section
set_option autoImplicit false

open MeasureTheory Set SWER5
open scoped ENNReal

namespace SWEColored

private abbrev RieszFeatureIndex := Ioi (0 : ℝ) × ℝ

private noncomputable def spatialFeatureMeasure (a : ℝ) : Measure RieszFeatureIndex :=
  if a = 0 then Measure.dirac (⟨1, zero_lt_one⟩, 0)
  else (((volume : Measure ℝ).comap Subtype.val).prod volume).withDensity
    fun q => ENNReal.ofReal (scaleWeight a q.1)

private theorem spatialFeatureMeasure_sigmaFinite (a : ℝ) : SigmaFinite (spatialFeatureMeasure a) := by
  have : LocallyCompactSpace (Ioi (0 : ℝ)) := isOpen_Ioi.locallyCompactSpace
  have : IsFiniteMeasureOnCompacts ((volume : Measure ℝ).comap
      (Subtype.val : Ioi (0 : ℝ) → ℝ)) :=
    IsFiniteMeasureOnCompacts.comap' (volume : Measure ℝ) continuous_subtype_val
      (MeasurableEmbedding.subtype_coe measurableSet_Ioi)
  unfold spatialFeatureMeasure
  split <;> infer_instance

private noncomputable def spatialFeature (a : ℝ) (x : ℝ) (q : RieszFeatureIndex) : ℝ≥0∞ :=
  if a = 0 then 1 else ENNReal.ofReal (gaussianFeature q.1 (x-q.2))

private theorem measurable_spatialFeature (a : ℝ) :
    Measurable (fun p : ℝ × RieszFeatureIndex => spatialFeature a p.1 p.2) := by
  by_cases ha : a = 0
  · simp only [spatialFeature, ite_eq_left ha]
    exact measurable_const
  · simp only [spatialFeature, ite_eq_right ha, gaussianFeature]
    have hs : Continuous (fun p : ℝ × RieszFeatureIndex => (p.2.1 : ℝ)) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
    exact (show Continuous (fun p : ℝ × RieszFeatureIndex =>
      (4 * (p.2.1 : ℝ) / Real.pi) ^ (1 / 4 : ℝ) *
      Real.exp (-2 * (p.2.1 : ℝ) * (p.1-p.2.2)^2)) by
        fun_prop (disch := norm_num)).measurable.ennreal_ofReal

private theorem lintegral_spatialFeature_overlap {a : ℝ} (ha : 0 ≤ a) (x y : ℝ) :
    (∫⁻ q, spatialFeature a x q * spatialFeature a y q ∂spatialFeatureMeasure a) =
      roughRieszFactor a (x-y) := by
  rcases ha.eq_or_lt with h | h
  · subst a
    simp [spatialFeature, spatialFeatureMeasure, roughRieszFactor]
  · simpa only [spatialFeature, spatialFeatureMeasure, roughRieszFactor, ite_eq_right h.ne']
      using lintegral_gaussian_overlap_withDensity h x y

private noncomputable def spatialFeatureProduct {n : ℕ} (a : ℝ)
    (x : Fin n → ℝ) (e : Fin n → RieszFeatureIndex) : ℝ≥0∞ :=
  ∏ i, spatialFeature a (x i) (e i)

attribute [local irreducible] spatialFeature in
private theorem measurable_spatialFeatureProduct {n : ℕ} (a : ℝ) :
    Measurable (fun p : (Fin n → ℝ) × (Fin n → RieszFeatureIndex) =>
      spatialFeatureProduct a p.1 p.2) := by
  unfold spatialFeatureProduct
  apply Finset.measurable_prod
  intro i _
  have h : Measurable (fun p : (Fin n → ℝ) × (Fin n → RieszFeatureIndex) => (p.1 i, p.2 i)) :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)
  exact (measurable_spatialFeature a).comp h

attribute [local irreducible] spatialFeature in
private theorem measurable_spatialFeature_fixedPoint (a x : ℝ) :
    Measurable (spatialFeature a x) :=
  (measurable_spatialFeature a).comp (measurable_const.prodMk measurable_id)

attribute [local irreducible] spatialFeature in
private theorem lintegral_spatialFeatureProduct_overlap {n : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (x y : Fin n → ℝ) :
    (∫⁻ e, spatialFeatureProduct a x e * spatialFeatureProduct a y e ∂
      Measure.pi (fun _ : Fin n => spatialFeatureMeasure a)) =
      ∏ i, roughRieszFactor a (x i-y i) := by
  have := spatialFeatureMeasure_sigmaFinite a
  simp only [spatialFeatureProduct, ← Finset.prod_mul_distrib]
  have h (i : Fin n) : Measurable (fun e => spatialFeature a (x i) e * spatialFeature a (y i) e) :=
    (measurable_spatialFeature_fixedPoint a (x i)).mul (measurable_spatialFeature_fixedPoint a (y i))
  rw [lintegral_coordinate_prod _ h]
  exact Finset.prod_congr rfl fun i _ => lintegral_spatialFeature_overlap ha (x i) (y i)

/-- The spatial Riesz pairing of two nonnegative functions of the spatial tuples. -/
noncomputable def spatialRieszPairing {n : ℕ} (a : ℝ)
    (f g : (Fin n → ℝ) → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ p : (Fin n → ℝ) × (Fin n → ℝ),
    f p.1 * g p.2 * ∏ i, roughRieszFactor a (p.1 i-p.2 i) ∂
    (volume : Measure (Fin n → ℝ)).prod volume

attribute [local irreducible] spatialFeatureProduct in
private theorem measurable_spatialFeatureProduct_fixed {n : ℕ} (a : ℝ) (x : Fin n → ℝ) :
    Measurable (spatialFeatureProduct a x) :=
  (measurable_spatialFeatureProduct a).comp (measurable_const.prodMk measurable_id)

attribute [local irreducible] spatialFeatureProduct in
private theorem spatialRieszPairing_eq_feature {n : ℕ} {a : ℝ} (ha : 0 ≤ a)
    {f g : (Fin n → ℝ) → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    spatialRieszPairing a f g =
      ∫⁻ e, (∫⁻ x, f x * spatialFeatureProduct a x e) *
        (∫⁻ y, g y * spatialFeatureProduct a y e) ∂
        Measure.pi (fun _ : Fin n => spatialFeatureMeasure a) := by
  let ν := Measure.pi (fun _ : Fin n => spatialFeatureMeasure a)
  have := spatialFeatureMeasure_sigmaFinite a
  have : SigmaFinite ν := by dsimp [ν]; infer_instance
  let F (p : (Fin n → ℝ) × (Fin n → RieszFeatureIndex)) :=
    f p.1 * spatialFeatureProduct a p.1 p.2
  let G (p : (Fin n → ℝ) × (Fin n → RieszFeatureIndex)) :=
    g p.1 * spatialFeatureProduct a p.1 p.2
  have hF : Measurable F := (hf.comp measurable_fst).mul (measurable_spatialFeatureProduct a)
  have hG : Measurable G := (hg.comp measurable_fst).mul (measurable_spatialFeatureProduct a)
  have hcross : Measurable (fun p : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → RieszFeatureIndex) =>
      F (p.1.1, p.2) * G (p.1.2, p.2)) :=
    (hF.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (hG.comp (measurable_fst.snd.prodMk measurable_snd))
  calc
    _ = ∫⁻ p : (Fin n → ℝ) × (Fin n → ℝ), ∫⁻ e, F (p.1,e) * G (p.2,e) ∂ν ∂
        (volume : Measure (Fin n → ℝ)).prod volume := by
      apply lintegral_congr
      intro p
      rw [← lintegral_spatialFeatureProduct_overlap ha p.1 p.2]
      have hh : Measurable (fun e => spatialFeatureProduct a p.1 e * spatialFeatureProduct a p.2 e) :=
        (measurable_spatialFeatureProduct_fixed a p.1).mul
          (measurable_spatialFeatureProduct_fixed a p.2)
      rw [← lintegral_const_mul _ hh]
      apply lintegral_congr
      intro e
      dsimp only [F, G]
      ac_rfl
    _ = ∫⁻ e, ∫⁻ p : (Fin n → ℝ) × (Fin n → ℝ), F (p.1,e) * G (p.2,e) ∂
        (volume : Measure (Fin n → ℝ)).prod volume ∂ν := lintegral_lintegral_swap hcross.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro e
      exact lintegral_prod_mul (hF.comp (measurable_id.prodMk measurable_const)).aemeasurable
        (hG.comp (measurable_id.prodMk measurable_const)).aemeasurable

private theorem two_mul_le_squares (x y : ℝ≥0∞) :
    2 * (x*y) ≤ x^2 + y^2 := by
  by_cases hx : x = ∞
  · simp [hx]
  by_cases hy : y = ∞
  · simp [hy]
  lift x to NNReal using hx
  lift y to NNReal using hy
  rw [← mul_assoc]
  exact_mod_cast (two_mul_le_add_sq x y)

/-- The mixed spatial pairing is at most half the sum of the two
self-pairings. The inequality holds even before their finiteness is known. -/
theorem two_mul_spatialRieszPairing_le {n : ℕ} {a : ℝ} (ha : 0 ≤ a)
    {f g : (Fin n → ℝ) → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    2 * spatialRieszPairing a f g ≤ spatialRieszPairing a f f + spatialRieszPairing a g g := by
  rw [spatialRieszPairing_eq_feature ha hf hg, spatialRieszPairing_eq_feature ha hf hf,
    spatialRieszPairing_eq_feature ha hg hg]
  let F (e : Fin n → RieszFeatureIndex) := ∫⁻ x, f x * spatialFeatureProduct a x e
  let G (e : Fin n → RieszFeatureIndex) := ∫⁻ x, g x * spatialFeatureProduct a x e
  have hF : Measurable F :=
    ((hf.comp measurable_fst).mul (measurable_spatialFeatureProduct a)).lintegral_prod_left'
  have hG : Measurable G :=
    ((hg.comp measurable_fst).mul (measurable_spatialFeatureProduct a)).lintegral_prod_left'
  let μ := Measure.pi (fun _ : Fin n => spatialFeatureMeasure a)
  change 2 * (∫⁻ e, F e * G e ∂μ) ≤
    (∫⁻ e, F e * F e ∂μ) + ∫⁻ e, G e * G e ∂μ
  have hFG : Measurable (fun e => F e * G e) := hF.mul hG
  have hFF : Measurable (fun e => F e * F e) := hF.mul hF
  rw [← lintegral_const_mul _ hFG, ← lintegral_add_left hFF]
  exact lintegral_mono fun e => by simpa only [pow_two] using two_mul_le_squares (F e) (G e)

/-- Product of temporal Riesz factors for two time lists. -/
noncomputable def roughTimeWeight {n : ℕ} (b : ℝ) (t s : Fin n → ℝ) : ℝ≥0∞ :=
  ∏ i, roughRieszFactor b (t i-s i)

attribute [local irreducible] roughRieszFactor in
private theorem measurable_roughTimeWeight (n : ℕ) (b : ℝ) :
    Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => roughTimeWeight b p.1 p.2) := by
  unfold roughTimeWeight
  apply Finset.measurable_prod
  intro i _
  have h : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => p.1 i-p.2 i) :=
    ((measurable_pi_apply i).comp measurable_fst).sub ((measurable_pi_apply i).comp measurable_snd)
  exact (measurable_roughRieszFactor b).comp h

private theorem roughRieszFactor_even {a : ℝ} (ha : 0 ≤ a) (x : ℝ) :
    roughRieszFactor a (-x) = roughRieszFactor a x := by
  by_cases hx : x = 0
  · simp [hx]
  rw [roughRieszFactor_eq_rpow ha (neg_ne_zero.mpr hx), roughRieszFactor_eq_rpow ha hx, abs_neg]

private theorem roughTimeWeight_swap {n : ℕ} {b : ℝ} (hb : 0 ≤ b) (t s : Fin n → ℝ) :
    roughTimeWeight b s t = roughTimeWeight b t s := by
  unfold roughTimeWeight
  apply Finset.prod_congr rfl
  intro i _
  rw [← neg_sub, roughRieszFactor_even hb]

/-- Product Lebesgue measure on the closed unit-time box. -/
noncomputable def roughTimeMeasure (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ => (volume : Measure ℝ).restrict (Icc 0 1)

/-- Each row of the temporal product kernel has uniformly bounded mass. -/
theorem lintegral_roughTimeWeight_le {n : ℕ} {b : ℝ} (hb : b ∈ Ico (0 : ℝ) 1) (t : Fin n → ℝ) :
    (∫⁻ s, roughTimeWeight b t s ∂roughTimeMeasure n) ≤
      ENNReal.ofReal (2/(1-b)+1) ^ n := by
  unfold roughTimeWeight roughTimeMeasure
  have h (i : Fin n) : Measurable (fun s : ℝ => roughRieszFactor b (t i-s)) :=
    (measurable_roughRieszFactor b).comp (measurable_const.sub measurable_id)
  rw [lintegral_coordinate_prod (fun i s => roughRieszFactor b (t i-s)) h]
  calc
    _ ≤ ∏ _ : Fin n, ENNReal.ofReal (2/(1-b)+1) :=
      Finset.prod_le_prod fun i _ => by
        simpa only [sub_zero, Real.one_rpow, mul_one] using
          lintegral_roughRieszFactor_interval_le hb (zero_lt_one : (0 : ℝ) < 1) (t i)
    _ = _ := by simp

attribute [local irreducible] roughTimeWeight in
private theorem timeRow_first_le {n : ℕ} {b : ℝ} (hb : b ∈ Ico (0 : ℝ) 1)
    {L : (Fin n → ℝ) → ℝ≥0∞} (hL : Measurable L) :
    (∫⁻ p : (Fin n → ℝ) × (Fin n → ℝ), L p.1 * roughTimeWeight b p.1 p.2
      ∂(roughTimeMeasure n).prod (roughTimeMeasure n)) ≤
      ENNReal.ofReal (2/(1-b)+1)^n * ∫⁻ t, L t ∂roughTimeMeasure n := by
  have : SigmaFinite (roughTimeMeasure n) := by unfold roughTimeMeasure; infer_instance
  have hP : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      L p.1 * roughTimeWeight b p.1 p.2) :=
    (hL.comp measurable_fst).mul (measurable_roughTimeWeight n b)
  rw [lintegral_prod _ hP.aemeasurable, ← lintegral_const_mul' _ _
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
  apply lintegral_mono
  intro t
  change (∫⁻ s, L t * roughTimeWeight b t s ∂roughTimeMeasure n) ≤ _
  have hrow : Measurable (roughTimeWeight b t) :=
    (measurable_roughTimeWeight n b).comp (measurable_const.prodMk measurable_id)
  rw [lintegral_const_mul _ hrow]
  exact (mul_le_mul' le_rfl (lintegral_roughTimeWeight_le hb t)).trans_eq (mul_comm _ _)

private theorem timeRow_second_le {n : ℕ} {b : ℝ} (hb : b ∈ Ico (0 : ℝ) 1)
    {L : (Fin n → ℝ) → ℝ≥0∞} (hL : Measurable L) :
    (∫⁻ p : (Fin n → ℝ) × (Fin n → ℝ), L p.2 * roughTimeWeight b p.1 p.2
      ∂(roughTimeMeasure n).prod (roughTimeMeasure n)) ≤
      ENNReal.ofReal (2/(1-b)+1)^n * ∫⁻ t, L t ∂roughTimeMeasure n := by
  have : SigmaFinite (roughTimeMeasure n) := by unfold roughTimeMeasure; infer_instance
  rw [← lintegral_prod_swap]
  simp_rw [Prod.fst_swap, Prod.snd_swap, roughTimeWeight_swap hb.1]
  exact timeRow_first_le hb hL

attribute [local irreducible] spatialRieszPairing in
private theorem measurable_spatialRieszPairing_slices {n : ℕ} (a : ℝ)
    {F : (Fin n → ℝ) × (Fin n → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      spatialRieszPairing a (fun x => F (p.1,x)) (fun x => F (p.2,x))) := by
  unfold spatialRieszPairing
  let K (p : ((Fin n → ℝ) × (Fin n → ℝ)) × ((Fin n → ℝ) × (Fin n → ℝ))) :=
    F (p.1.1,p.2.1) * F (p.1.2,p.2.2) *
      ∏ i, roughRieszFactor a (p.2.1 i-p.2.2 i)
  change Measurable (fun p => ∫⁻ s, K (p,s) ∂(volume : Measure (Fin n → ℝ)).prod volume)
  apply Measurable.lintegral_prod_right' (f := K)
  have h₁ : Measurable (fun p : ((Fin n → ℝ) × (Fin n → ℝ)) × ((Fin n → ℝ) × (Fin n → ℝ)) =>
    F (p.1.1, p.2.1)) := hF.comp (measurable_fst.fst.prodMk measurable_snd.fst)
  have h₂ : Measurable (fun p : ((Fin n → ℝ) × (Fin n → ℝ)) × ((Fin n → ℝ) × (Fin n → ℝ)) =>
    F (p.1.2, p.2.2)) := hF.comp (measurable_fst.snd.prodMk measurable_snd.snd)
  unfold K
  apply (h₁.mul h₂).mul
  apply Finset.measurable_prod
  intro i _
  have h₃ : Measurable (fun p : ((Fin n → ℝ) × (Fin n → ℝ)) × ((Fin n → ℝ) × (Fin n → ℝ)) =>
      p.2.1 i-p.2.2 i) :=
    ((measurable_pi_apply i).comp measurable_snd.fst).sub ((measurable_pi_apply i).comp measurable_snd.snd)
  exact (measurable_roughRieszFactor a).comp h₃

attribute [local irreducible] spatialRieszPairing roughTimeWeight in
/-- Integrating the two spatial pairings against the temporal Riesz
kernel reduces the quadratic estimate to the shared-time self-pairing. -/
theorem lintegral_spatialRieszPairing_time_le {n : ℕ} {a b : ℝ} (ha : 0 ≤ a)
    (hb : b ∈ Ico (0 : ℝ) 1) {F : (Fin n → ℝ) × (Fin n → ℝ) → ℝ≥0∞}
    (hF : Measurable F) :
    (∫⁻ p : (Fin n → ℝ) × (Fin n → ℝ),
        spatialRieszPairing a (fun x => F (p.1,x)) (fun x => F (p.2,x)) *
          roughTimeWeight b p.1 p.2 ∂(roughTimeMeasure n).prod (roughTimeMeasure n)) ≤
      ENNReal.ofReal (2/(1-b)+1)^n *
        ∫⁻ t, spatialRieszPairing a (fun x => F (t,x)) (fun x => F (t,x)) ∂roughTimeMeasure n := by
  let L (t : Fin n → ℝ) := spatialRieszPairing a (fun x => F (t,x)) (fun x => F (t,x))
  let P (p : (Fin n → ℝ) × (Fin n → ℝ)) :=
    spatialRieszPairing a (fun x => F (p.1,x)) (fun x => F (p.2,x))
  let W (p : (Fin n → ℝ) × (Fin n → ℝ)) := roughTimeWeight b p.1 p.2
  let μ := roughTimeMeasure n
  let C := ENNReal.ofReal (2/(1-b)+1)^n
  have hP : Measurable P := measurable_spatialRieszPairing_slices a hF
  have hL : Measurable L := hP.comp (measurable_id.prodMk measurable_id)
  have hW : Measurable W := measurable_roughTimeWeight n b
  have hfirst : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => L p.1 * W p) :=
    (hL.comp measurable_fst).mul hW
  change (∫⁻ p, P p * W p ∂μ.prod μ) ≤ C * ∫⁻ t, L t ∂μ
  apply (ENNReal.mul_le_mul_iff_left (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)).mp
  simp_rw [mul_comm _ (2 : ℝ≥0∞)]
  have hPW : Measurable (fun p => P p * W p) := hP.mul hW
  rw [← lintegral_const_mul _ hPW]
  calc
    _ ≤ ∫⁻ p, L p.1 * W p + L p.2 * W p ∂μ.prod μ := by
      apply lintegral_mono
      intro p
      have hslice (t : Fin n → ℝ) : Measurable (fun x => F (t,x)) :=
        hF.comp (measurable_const.prodMk measurable_id)
      have hp : 2 * P p ≤ L p.1 + L p.2 :=
        two_mul_spatialRieszPairing_le ha (hslice p.1) (hslice p.2)
      change 2 * (P p * W p) ≤ L p.1 * W p + L p.2 * W p
      rw [← mul_assoc, ← add_mul]
      exact mul_le_mul' hp le_rfl
    _ ≤ _ := by
      rw [lintegral_add_left hfirst, two_mul]
      exact add_le_add (timeRow_first_le hb hL) (timeRow_second_le hb hL)

end SWEColored
