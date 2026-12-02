module

public import SWEExactMomentsR6.DeterministicWaveEnergyData
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic

/-!
Unqualified numbered references are to the deterministic wave note, arXiv:2611.38873v1.
-/

@[expose] public section
set_option autoImplicit false

open MeasureTheory Set Filter SWER6Amplitude
open scoped Topology

namespace SWEColored

private theorem continuous_spatialSection_on_time_set {S : Set ℝ} {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (S ×ˢ univ)) {t : ℝ}
    (ht : t ∈ S) : Continuous (f t) :=
  hf.comp_continuous (continuous_const.prodMk continuous_id) fun x => ⟨ht,mem_univ x⟩

private theorem continuousOn_waveIntegral_of_support {S : Set ℝ} {f : ℝ → ℝ → ℝ} (L : ℝ)
    (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2))
    (hz : ∀ t ∈ S, ∀ x, L < |x| → f t x = 0) :
    ContinuousOn (fun t => ∫ x, f t x) S := by
  let K := Icc (-L) L
  let g : S → ℝ → ℝ := fun t x => f t.val x
  have hgc : Continuous (fun p : S × ℝ => g p.1 p.2) :=
    hf.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun t : S => ∫ x, g t x)
  have he (t : S) : (∫ x in K, g t x) = ∫ x, g t x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      hz t.val t.property x (lt_of_not_ge fun h => hx (abs_le.mp h))
  simp_rw [← he]
  rw [continuous_iff_continuousAt]
  intro t
  obtain ⟨a,b,ht,htn,_⟩ := exists_Icc_mem_subset_of_mem_nhds (univ_mem : (univ : Set ℝ) ∈ 𝓝 t.val)
  have hK : IsCompact (Icc a b ×ˢ K) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  have hnt : ∀ᶠ s : S in 𝓝 t, s.val ∈ Icc a b :=
    continuous_subtype_val.continuousAt.eventually htn
  refine continuousAt_of_dominated (bound := fun _ => C)
    (Eventually.of_forall fun s => (hgc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ?_ (integrableOn_const (hs := measure_Icc_lt_top.ne)) ?_
  · filter_upwards [hnt] with s hs
    filter_upwards [ae_restrict_mem (μ := volume) (s := K) measurableSet_Icc] with x hx
    exact hC (s.val,x) ⟨hs,hx⟩
  · exact Eventually.of_forall fun x =>
      (hgc.comp (continuous_id.prodMk continuous_const)).continuousAt

private theorem hasDerivAt_waveIntegral_of_support {S : Set ℝ} (ho : IsOpen S)
    {f g : ℝ → ℝ → ℝ} (L : ℝ) {t : ℝ} (ht : t ∈ S)
    (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2))
    (hg : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (S ×ˢ univ))
    (hd : ∀ s ∈ S, ∀ x, HasDerivAt (fun u => f u x) (g s x) s)
    (hz : ∀ s ∈ S, ∀ x, L < |x| → f s x = 0)
    (hgz : ∀ x, L < |x| → g t x = 0) :
    HasDerivAt (fun s => ∫ x, f s x) (∫ x, g t x) t := by
  let K := Icc (-L) L
  obtain ⟨a,b,ht',htn,hsub⟩ := exists_Icc_mem_subset_of_mem_nhds (ho.mem_nhds ht)
  have hK : IsCompact (Icc a b ×ˢ K) := isCompact_Icc.prod isCompact_Icc
  have hs : Icc a b ×ˢ K ⊆ S ×ˢ (univ : Set ℝ) := fun p hp => ⟨hsub hp.1,mem_univ _⟩
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn (hg.mono hs)
  have hfc (s : ℝ) : Continuous (f s) := hf.comp (continuous_const.prodMk continuous_id)
  have hgc : Continuous (g t) := continuous_spatialSection_on_time_set hg ht
  let μ := (volume : Measure ℝ).restrict K
  have hi : Integrable (f t) μ :=
    (hfc t).continuousOn.integrableOn_compact isCompact_Icc
  have hbound : ∀ᵐ x ∂μ, ∀ s ∈ Icc a b, ‖g s x‖ ≤ C := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := K) measurableSet_Icc] with x hx
    exact fun s hs => hC (s,x) ⟨hs,hx⟩
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := f)
    (F' := g) htn (Eventually.of_forall fun s => (hfc s).aestronglyMeasurable)
    hi hgc.aestronglyMeasurable hbound (integrableOn_const (hs := measure_Icc_lt_top.ne))
    (Eventually.of_forall fun x s hs => hd s (hsub hs) x)).2
  have he : (∫ x in K, g t x) = ∫ x, g t x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      hgz x (lt_of_not_ge fun h => hx (abs_le.mp h))
  change HasDerivAt (fun s => ∫ x in K, f s x) (∫ x in K, g t x) t at h
  rw [he] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [ho.mem_nhds ht] with s hs
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
    hz s hs x (lt_of_not_ge fun h => hx (abs_le.mp h))).symm

private theorem spatial_parts_of_vanishing {u v U V : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hu : ∀ x, HasDerivAt u (U x) x) (hv : ∀ x, HasDerivAt v (V x) x)
    (hU : Continuous U) (hV : Continuous V)
    (huz : ∀ x, L < |x| → u x = 0) (hvz : ∀ x, L < |x| → v x = 0) :
    (∫ x, u x*V x) = -(∫ x, U x*v x) := by
  let a := -(L+1)
  let b := L+1
  have hab : a ≤ b := by dsimp [a,b]; linarith
  have haz : u a = 0 := by
    apply huz
    dsimp [a]
    rw [abs_neg, abs_of_nonneg (by linarith : 0 ≤ L+1)]
    linarith
  have hbz : u b = 0 := by
    apply huz
    dsimp [b]
    rw [abs_of_nonneg (by linarith : 0 ≤ L+1)]
    linarith
  have hOutside (x : ℝ) (hx : x ∉ Ioc a b) : L < |x| := by
    by_contra! h
    obtain ⟨hlo,hhi⟩ := abs_le.mp h
    exact hx ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
  have hu' : Continuous u := continuous_iff_continuousAt.mpr fun x => (hu x).continuousAt
  have hv' : Continuous v := continuous_iff_continuousAt.mpr fun x => (hv x).continuousAt
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hu'.continuousOn hv'.continuousOn (fun x _ => hu x) (fun x _ => hv x)
    (hU.intervalIntegrable a b) (hV.intervalIntegrable a b)
  rw [haz,hbz,zero_mul,zero_mul,sub_self,zero_sub] at h
  simp only [intervalIntegral.integral_of_le hab] at h
  have hp : (∫ x in Ioc a b, u x*V x) = ∫ x, u x*V x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [huz x (hOutside x hx),zero_mul]
  have hn : (∫ x in Ioc a b, U x*v x) = ∫ x, U x*v x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [hvz x (hOutside x hx),mul_zero]
  rwa [hp,hn] at h

private theorem hasDerivAt_weighted_wave_sq {S : Set ℝ} (hS : IsOpen S)
    {f g : ℝ → ℝ → ℝ} {W : ℝ → ℝ} (L : ℝ) {t : ℝ} (ht : t ∈ S)
    (hW : Continuous W) (hf : Continuous (fun q : ℝ × ℝ => f q.1 q.2))
    (hg : ContinuousOn (fun q : ℝ × ℝ => g q.1 q.2) (S ×ˢ univ))
    (hd : ∀ s ∈ S, ∀ x, HasDerivAt (fun v => f v x) (g s x) s)
    (hz : ∀ s ∈ S, ∀ x, L < |x| → f s x = 0) :
    HasDerivAt (fun s => ∫ x, W x*(f s x)^2) (∫ x, 2*W x*f t x*g t x) t := by
  have hW' : Continuous (fun q : ℝ × ℝ => W q.2) := hW.comp continuous_snd
  have hp : Continuous (fun q : ℝ × ℝ => W q.2*(f q.1 q.2)^2) := hW'.mul (hf.pow 2)
  have hq : ContinuousOn (fun q : ℝ × ℝ => 2*W q.2*f q.1 q.2*g q.1 q.2) (S ×ˢ univ) :=
    ((continuous_const.mul hW').mul hf).continuousOn.mul hg
  apply hasDerivAt_waveIntegral_of_support hS L ht hp hq
  · intro s hs x
    have h := ((hd s hs x).pow 2).const_mul (W x)
    convert h using 1
    ring
  · intro s hs x hx
    rw [hz s hs x hx,pow_two,zero_mul,mul_zero]
  · intro x hx
    rw [hz t ht x hx,mul_zero,zero_mul]

private theorem continuousOn_of_unitTime {S : Set ℝ} (hS : S ⊆ Icc (0 : ℝ) 1)
    {f : ℝ → ℝ → ℝ} {g : UnitTime → ℝ → ℝ}
    (h : Continuous (fun p : UnitTime × ℝ => g p.1 p.2))
    (he : ∀ t : UnitTime, t.val ∈ S → ∀ x, f t.val x = g t x) :
    ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (S ×ˢ univ) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let pmap (p : (S ×ˢ (univ : Set ℝ))) : UnitTime × ℝ :=
    (⟨p.val.1,hS p.property.1⟩,p.val.2)
  have hpm : Continuous pmap :=
    ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
      (continuous_snd.comp continuous_subtype_val)
  have hc := h.comp hpm
  have hag : ((fun p : UnitTime × ℝ => g p.1 p.2) ∘ pmap) =
      fun p : (S ×ˢ (univ : Set ℝ)) => f p.val.1 p.val.2 :=
    funext fun p => (he ⟨p.val.1,hS p.property.1⟩ p.property.1 p.val.2).symm
  rw [hag] at hc
  exact hc

private theorem waveEnergy_deriv_pairings {R η : ℝ} (hR : 0 < R)
    {W u ut ux X M : ℝ → ℝ} (hW : Continuous W)
    (hu : Continuous u) (ht : Continuous ut) (hX : Continuous X)
    (hts : HasCompactSupport ut)
    (hparts : (∫ x, ut x*X x) = -(∫ x, M x*ux x)) :
    (1/R^2)*(∫ x, 2*ut x*(R^2*(X x+W x*u x))) +
      (∫ x, 2*ux x*M x) + (∫ x, 2*(2*spatialLambda W+η-W x)*u x*ut x) =
      2*(2*spatialLambda W+η)*(∫ x, u x*ut x) := by
  let a := 2*spatialLambda W+η
  have hTX : Integrable (fun x => ut x*X x) :=
    (ht.mul hX).integrable_of_hasCompactSupport hts.mul_right
  have hTW : Integrable (fun x => ut x*(W x*u x)) :=
    (ht.mul (hW.mul hu)).integrable_of_hasCompactSupport hts.mul_right
  have hUT : Integrable (fun x => u x*ut x) :=
    (hu.mul ht).integrable_of_hasCompactSupport hts.mul_left
  have h1 : (fun x => 2*ut x*(R^2*(X x+W x*u x))) =
      fun x => (2*R^2)*(ut x*X x+ut x*(W x*u x)) := by
    funext x
    ring
  have h2 : (fun x => 2*ux x*M x) = fun x => 2*(M x*ux x) := by
    funext x
    ring
  have h3 : (fun x => 2*(2*spatialLambda W+η-W x)*u x*ut x) =
      fun x => (2*a)*(u x*ut x)-2*(ut x*(W x*u x)) := by
    funext x
    dsimp [a]
    ring
  rw [h1,h2,h3,integral_const_mul,integral_add hTX hTW,integral_const_mul,
    integral_sub (hUT.const_mul _) (hTW.const_mul 2),integral_const_mul,integral_const_mul,hparts]
  field_simp
  ring

private theorem waveEnergy_hasDerivAt_of_fields {S : Set ℝ} (hS : IsOpen S)
    {R η L : ℝ} (hR : 0 < R) (hL : 0 ≤ L) {W : ℝ → ℝ} (hW : Continuous W)
    {u ut ux X M : ℝ → ℝ → ℝ}
    (hU : Continuous (fun p : ℝ × ℝ => u p.1 p.2))
    (hT : Continuous (fun p : ℝ × ℝ => ut p.1 p.2))
    (hX : Continuous (fun p : ℝ × ℝ => ux p.1 p.2))
    (hXX : ContinuousOn (fun p : ℝ × ℝ => X p.1 p.2) (S ×ˢ univ))
    (hM : ContinuousOn (fun p : ℝ × ℝ => M p.1 p.2) (S ×ˢ univ))
    (hDt : ∀ s ∈ S, ∀ x, HasDerivAt (fun v => u v x) (ut s x) s)
    (hDtt : ∀ s ∈ S, ∀ x, HasDerivAt (fun v => ut v x)
      (R^2*(X s x+W x*u s x)) s)
    (hDxt : ∀ s ∈ S, ∀ x, HasDerivAt (fun v => ux v x) (M s x) s)
    (hDtx : ∀ s ∈ S, ∀ x, HasDerivAt (ut s) (M s x) x)
    (hDxx : ∀ s ∈ S, ∀ x, HasDerivAt (ux s) (X s x) x)
    (hz : ∀ s ∈ S, ∀ x, L < |x| → u s x = 0 ∧ ut s x = 0 ∧ ux s x = 0)
    {t : ℝ} (ht : t ∈ S) (hTc : HasCompactSupport (ut t)) :
    HasDerivAt (fun s => waveSlabEnergy R η W (u s) (ut s) (ux s))
      (2*(2*spatialLambda W+η)*(∫ x, u t x*ut t x)) t := by
  have hW' : Continuous (fun q : ℝ × ℝ => W q.2) := hW.comp continuous_snd
  have hP : ContinuousOn (fun q : ℝ × ℝ => R^2*(X q.1 q.2+W q.2*u q.1 q.2)) (S ×ˢ univ) :=
    continuousOn_const.mul (hXX.add (hW'.mul hU).continuousOn)
  have hUt s hs x hx := (hz s hs x hx).1
  have hTt s hs x hx := (hz s hs x hx).2.1
  have hXt s hs x hx := (hz s hs x hx).2.2
  have hkin := hasDerivAt_weighted_wave_sq hS L ht (continuous_const (y := (1 : ℝ)))
    hT hP hDtt hTt
  have hgrad := hasDerivAt_weighted_wave_sq hS L ht (continuous_const (y := (1 : ℝ)))
    hX hM hDxt hXt
  have hmass := hasDerivAt_weighted_wave_sq hS L ht
    ((continuous_const (y := 2*spatialLambda W+η)).sub hW)
    hU hT.continuousOn hDt hUt
  simp only [one_mul,mul_one] at hkin hgrad
  have hraw := ((hkin.const_mul (1/R^2)).fun_add hgrad).fun_add hmass
  have hxc := continuous_spatialSection_on_time_set hXX ht
  have hmc := continuous_spatialSection_on_time_set hM ht
  have hparts := spatial_parts_of_vanishing hL (hDtx t ht) (hDxx t ht) hmc hxc
    (hTt t ht) (hXt t ht)
  have hi := waveEnergy_deriv_pairings (η := η) (u := u t) (ut := ut t) hR hW
    (hU.comp (continuous_const.prodMk continuous_id))
    (hT.comp (continuous_const.prodMk continuous_id)) hxc hTc hparts
  unfold waveSlabEnergy
  rw [← hi]
  simpa only [Pi.sub_apply] using hraw

/-- The differentiated energy identity in the proof of (3.10).
The spatial integrations by parts cancel the two mixed pairings. -/
theorem frozenWaveSlabEnergy_hasDerivAt {m : ℕ} (hm : 0 < m) {R B : ℝ}
    (hR : 0 < R) (hB : 0 ≤ B) {w : ℝ → ℝ} (hw : 0 ≤ w (1/(m : ℝ)))
    {V : UnitTime → ℝ → ℝ}
    (hV : Measurable (fun q : UnitTime × ℝ => V q.1 q.2))
    (hV0 : ∀ t x, 0 ≤ V t x) (hVB : ∀ t x, V t x ≤ B)
    (hVc : ∀ t, ContDiff ℝ 1 (V t)) (η : ℝ) (i : Fin m)
    {t : ℝ} (ht : t ∈ waveSlabTime m i) :
    let u := frozenWaveAmbient m hm w V R
    HasDerivAt (frozenWaveSlabEnergy m hm w V R η i)
      (2*(2*spatialLambda (frozenWaveBlock m w V i)+η)*
        ∫ x, u t x*deriv (fun s => u s x) t) t := by
  dsimp only
  obtain ⟨u,hu⟩ : ∃ u : ℝ → ℝ → ℝ, u = frozenWaveAmbient m hm w V R := ⟨_,rfl⟩
  let W := frozenWaveBlock m w V i
  let S := waveSlabTime m i
  let ut (s x : ℝ) := deriv (fun v => u v x) s
  let ux (s : ℝ) := deriv (u s)
  let X (s : ℝ) := deriv (ux s)
  let Hx (s : ℝ) := deriv (frozenWaveSource m hm w V R s)
  let g := deriv (deriv (waveCutoffProfile R))
  let M (s x : ℝ) := R/2*(g (x+R*s)-g (x-R*s)) +
    R^2/2*(waveConeEdge R Hx s x+waveConeEdge (-R) Hx s x)
  have hvc (s : UnitTime) : Continuous (V s) := (hVc s).continuous
  have hW : Continuous W := (frozenWaveBlock_contDiff_one w hVc i).continuous
  have hS : IsOpen S := isOpen_Ioo
  have hsub : S ⊆ Icc (0 : ℝ) 1 := fun _ hs =>
    let hb := waveSlabTime_subset hm i hs
    ⟨hb.1.le,hb.2.le⟩
  have huC := (frozenWaveAmbient_contDiff_one hm hR hB hw hV hV0 hVB hvc).continuous
  have hp := frozenWaveAmbient_continuous_firstPartials hm hR hB hw hV hV0 hVB hvc
  rw [← hu] at huC hp
  have hmix := frozenWaveAmbient_mixedDerivatives hm hR hB hw hV hV0 hVB hVc
  dsimp only at hmix
  rw [← hu] at hmix
  obtain ⟨hMC,hMD⟩ := hmix
  have hM : ContinuousOn (fun p : ℝ × ℝ => M p.1 p.2) (S ×ˢ univ) :=
    continuousOn_of_unitTime hsub (g := fun q x => M q.val x) hMC (fun _ _ _ => rfl)
  have hEq (q : UnitTime) : u q.val = frozenWaveSolution m hm w V R q := by
    rw [hu]
    exact funext (frozenWaveAmbient_eq_solution hm hR hB hw hV hV0 hVB q)
  have hXX : ContinuousOn (fun p : ℝ × ℝ => X p.1 p.2) (S ×ˢ univ) :=
    continuousOn_of_unitTime hsub
      (g := fun q : UnitTime => deriv (deriv (frozenWaveSolution m hm w V R q)))
      (continuous_frozenWaveSolution_secondSpatialDerivative hm hR hB hw hV hV0 hVB hVc)
      (fun q _ x => by change deriv (deriv (u q.val)) x = _; rw [hEq q])
  have hDt (s : ℝ) (_ : s ∈ S) (x : ℝ) : HasDerivAt (fun v => u v x) (ut s x) s := by
    have hd := (frozenWaveAmbient_firstDerivatives hm hR hB hw hV hV0 hVB hvc s x).2
    rw [← hu] at hd
    change HasDerivAt (fun v => u v x) (deriv (fun v => u v x) s) s
    rw [hd.deriv]
    exact hd
  have hDtt (s : ℝ) (hs : s ∈ S) (x : ℝ) :
      HasDerivAt (fun v => ut v x) (R^2*(X s x+W x*u s x)) s := by
    have hd := (frozenWaveAmbient_slabSecondDerivatives hm hR hB hw hV hV0 hVB hVc i hs x).2.2
    rw [← hu] at hd
    exact hd
  have hDxt (s : ℝ) (hs : s ∈ S) (x : ℝ) : HasDerivAt (fun v => ux v x) (M s x) s :=
    (hMD ⟨s,hsub hs⟩ x).1.hasDerivAt (Filter.mem_of_superset (hS.mem_nhds hs) hsub)
  have hDtx (s : ℝ) (hs : s ∈ S) (x : ℝ) : HasDerivAt (ut s) (M s x) x :=
    (hMD ⟨s,hsub hs⟩ x).2
  have hDxx (s : ℝ) (hs : s ∈ S) (x : ℝ) : HasDerivAt (ux s) (X s x) x := by
    change HasDerivAt (deriv (u s)) (deriv (deriv (u s)) x) x
    rw [hEq ⟨s,hsub hs⟩]
    have hd := frozenWaveSolution_secondSpatialDerivative hm hR hB hw hV hV0 hVB hVc ⟨s,hsub hs⟩ x
    rw [hd.deriv]
    exact hd
  have hz (s : ℝ) (hs : s ∈ S) (x : ℝ) (hx : 2*(R+1)+R < |x|) :
      u s x = 0 ∧ ut s x = 0 ∧ ux s x = 0 := by
    have h := frozenWaveAmbient_firstPartials_zero_outside hm hR hB hw hV hV0 hVB
      hvc ⟨s,hsub hs⟩ x hx
    dsimp only at h
    rw [← hu] at h
    exact ⟨h.1,h.2.2,h.2.1⟩
  have hcs := (frozenWaveAmbient_energySections hm hR hB hw hV hV0 hVB hvc ⟨t,hsub ht⟩).2.2.2.2
  rw [← hu] at hcs
  unfold frozenWaveSlabEnergy
  rw [← hu]
  exact waveEnergy_hasDerivAt_of_fields (W := W) (u := u) (ut := ut) (ux := ux)
    (η := η) hS hR (by positivity) hW huC hp.2 hp.1 hXX hM hDt hDtt hDxt hDtx hDxx hz ht hcs

private theorem continuousOn_waveSlabEnergy_of_fields {S : Set ℝ} {R η L : ℝ}
    {W : ℝ → ℝ} (hW : Continuous W) {u ut ux : ℝ → ℝ → ℝ}
    (hU : Continuous (fun p : ℝ × ℝ => u p.1 p.2))
    (hT : Continuous (fun p : ℝ × ℝ => ut p.1 p.2))
    (hX : Continuous (fun p : ℝ × ℝ => ux p.1 p.2))
    (hz : ∀ s ∈ S, ∀ x, L < |x| → u s x = 0 ∧ ux s x = 0 ∧ ut s x = 0) :
    ContinuousOn (fun s => waveSlabEnergy R η W (u s) (ut s) (ux s)) S := by
  have hp : Continuous (fun p : ℝ × ℝ => (2*spatialLambda W+η-W p.2)*(u p.1 p.2)^2) :=
    (continuous_const.sub (hW.comp continuous_snd)).mul (hU.pow 2)
  have hi := continuousOn_waveIntegral_of_support (f := fun s x => (ut s x)^2) L (hT.pow 2)
    (fun s hs x hx => by rw [(hz s hs x hx).2.2,zero_pow (by norm_num)])
  have hj := continuousOn_waveIntegral_of_support (f := fun s x => (ux s x)^2) L (hX.pow 2)
    (fun s hs x hx => by rw [(hz s hs x hx).2.1,zero_pow (by norm_num)])
  have hk := continuousOn_waveIntegral_of_support
    (f := fun s x => (2*spatialLambda W+η-W x)*(u s x)^2) L hp
    (fun s hs x hx => by rw [(hz s hs x hx).1,zero_pow (by norm_num),mul_zero])
  exact ((continuousOn_const.mul hi).add hj).add hk

/-- A fixed slab's energy is continuous on the closed unit time
interval, in particular at both endpoints of its own slab. -/
theorem frozenWaveSlabEnergy_continuousOn {m : ℕ} (hm : 0 < m) {R B : ℝ}
    (hR : 0 < R) (hB : 0 ≤ B) {w : ℝ → ℝ} (hw : 0 ≤ w (1/(m : ℝ)))
    {V : UnitTime → ℝ → ℝ}
    (hV : Measurable (fun q : UnitTime × ℝ => V q.1 q.2))
    (hV0 : ∀ t x, 0 ≤ V t x) (hVB : ∀ t x, V t x ≤ B)
    (hVc : ∀ t, ContDiff ℝ 1 (V t)) (η : ℝ) (i : Fin m) :
    ContinuousOn (frozenWaveSlabEnergy m hm w V R η i) (Icc 0 1) := by
  obtain ⟨u,hu⟩ : ∃ u : ℝ → ℝ → ℝ, u = frozenWaveAmbient m hm w V R := ⟨_,rfl⟩
  let ut (s x : ℝ) := deriv (fun v => u v x) s
  let ux (s : ℝ) := deriv (u s)
  have hvc (s : UnitTime) : Continuous (V s) := (hVc s).continuous
  have hW := (frozenWaveBlock_contDiff_one w hVc i).continuous
  have huC := (frozenWaveAmbient_contDiff_one hm hR hB hw hV hV0 hVB hvc).continuous
  have hp := frozenWaveAmbient_continuous_firstPartials hm hR hB hw hV hV0 hVB hvc
  rw [← hu] at huC hp
  have hz (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (x : ℝ) (hx : 2*(R+1)+R < |x|) :
      u s x = 0 ∧ ux s x = 0 ∧ ut s x = 0 := by
    have h := frozenWaveAmbient_firstPartials_zero_outside hm hR hB hw hV hV0 hVB
      hvc ⟨s,hs⟩ x hx
    dsimp only at h
    rw [← hu] at h
    exact h
  unfold frozenWaveSlabEnergy
  rw [← hu]
  exact continuousOn_waveSlabEnergy_of_fields (R := R) (η := η)
    (u := u) (ut := ut) (ux := ux) hW huC hp.2 hp.1 hz

private theorem waveEnergy_pairing_rate_bound {R η ℓ E : ℝ} (hR : 0 < R) (hη : 0 < η) (hℓ : 0 ≤ ℓ)
    {u ut : ℝ → ℝ} (hu : Integrable (fun x => (u x)^2))
    (hut : Integrable (fun x => (ut x)^2)) (hpair : Integrable (fun x => u x*ut x))
    (hE : (1/R^2)*(∫ x, (ut x)^2)+(ℓ+η)*(∫ x, (u x)^2) ≤ E) :
    2*(2*ℓ+η)*(∫ x, u x*ut x) ≤ (R*(2*ℓ+η)/Real.sqrt (ℓ+η))*E ∧
      (R*(2*ℓ+η)/Real.sqrt (ℓ+η))*E ≤ (2*R*Real.sqrt (ℓ+η))*E := by
  let k := Real.sqrt (ℓ+η)
  have hk : 0 < k := Real.sqrt_pos.2 (by linarith)
  have hk2 : k^2 = ℓ+η := Real.sq_sqrt (by linarith)
  have hpoint (x : ℝ) : (2*k/R)*(u x*ut x) ≤ (1/R^2)*(ut x)^2+(ℓ+η)*(u x)^2 := by
    rw [← hk2, show (1/R^2)*(ut x)^2 = (ut x/R)^2 by ring]
    calc
      (2*k/R)*(u x*ut x) ≤ (2*k/R)*(u x*ut x)+(ut x/R-k*u x)^2 :=
        le_add_of_nonneg_right (sq_nonneg _)
      _ = (ut x/R)^2+k^2*(u x)^2 := by ring
  have hi := integral_mono (hpair.const_mul (2*k/R))
    ((hut.const_mul (1/R^2)).add (hu.const_mul (ℓ+η))) hpoint
  simp only [Pi.add_apply] at hi
  rw [integral_const_mul, integral_add (hut.const_mul _) (hu.const_mul _),
    integral_const_mul, integral_const_mul] at hi
  have hJ := hi.trans hE
  let A := R*(2*ℓ+η)/k
  have hA : 0 ≤ A := div_nonneg (mul_nonneg hR.le (by linarith)) hk.le
  have hscale := mul_le_mul_of_nonneg_left hJ hA
  have he : A*((2*k/R)*(∫ x, u x*ut x)) = 2*(2*ℓ+η)*(∫ x, u x*ut x) := by
    dsimp [A]
    field_simp
  rw [he] at hscale
  refine ⟨hscale,?_⟩
  have hE0 : 0 ≤ E := le_trans
    (add_nonneg (mul_nonneg (by positivity) (integral_nonneg fun x => sq_nonneg _))
      (mul_nonneg (by linarith) (integral_nonneg fun x => sq_nonneg _))) hE
  apply mul_le_mul_of_nonneg_right _ hE0
  apply (div_le_iff₀ hk).2
  calc
    R*(2*ℓ+η) ≤ R*(2*(ℓ+η)) := mul_le_mul_of_nonneg_left (by linarith) hR.le
    _ = (2*R*k)*k := by rw [← hk2]; ring

/-- The interior differential inequality with both rates in the proof
of (3.10). The positive eta covers vanishing spatial spectral value. -/
theorem frozenWaveSlabEnergy_deriv_le {m : ℕ} (hm : 0 < m) {R B η : ℝ}
    (hR : 0 < R) (hB : 0 ≤ B) (hη : 0 < η) {w : ℝ → ℝ} (hw : 0 ≤ w (1/(m : ℝ)))
    {V : UnitTime → ℝ → ℝ}
    (hV : Measurable (fun q : UnitTime × ℝ => V q.1 q.2))
    (hV0 : ∀ t x, 0 ≤ V t x) (hVB : ∀ t x, V t x ≤ B)
    (hVc : ∀ t, ContDiff ℝ 1 (V t)) (i : Fin m)
    {t : ℝ} (ht : t ∈ waveSlabTime m i) :
    let lam := spatialLambda (frozenWaveBlock m w V i)
    let E := frozenWaveSlabEnergy m hm w V R η i
    deriv E t ≤ (R*(2*lam+η)/Real.sqrt (lam+η))*E t ∧
      (R*(2*lam+η)/Real.sqrt (lam+η))*E t ≤ (2*R*Real.sqrt (lam+η))*E t := by
  dsimp only
  have hb := waveSlabTime_subset hm i ht
  let τ : UnitTime := ⟨t,hb.1.le,hb.2.le⟩
  let W := frozenWaveBlock m w V i
  have hwc := (frozenWaveBlock_contDiff_one w hVc i).continuous
  have hw0 (x : ℝ) : 0 ≤ W x := add_nonneg (hV0 (waveBlockStart m i) x) hw
  have hwB (x : ℝ) : |W x| ≤ B+w (1/(m : ℝ)) := by
    rw [abs_of_nonneg (hw0 x)]
    change V (waveBlockStart m i) x+w (1/(m : ℝ)) ≤ _
    linarith [hVB (waveBlockStart m i) x]
  have hLambda := spatialLambda_nonneg W (B+w (1/(m : ℝ))) hwc.measurable hwB hw0
  have hc (s : UnitTime) : Continuous (V s) := (hVc s).continuous
  obtain ⟨hu,hut,hucs,_,hutcs⟩ := frozenWaveAmbient_energySections hm hR hB hw hV hV0 hVB hc τ
  let u := frozenWaveAmbient m hm w V R t
  let ut (x : ℝ) := deriv (fun s => frozenWaveAmbient m hm w V R s x) t
  have huSq : Integrable (fun x => (u x)^2) :=
    (hu.continuous.memLp_of_hasCompactSupport (p := 2) hucs).integrable_sq
  have htSq : Integrable (fun x => (ut x)^2) :=
    (hut.memLp_of_hasCompactSupport (p := 2) hutcs).integrable_sq
  have hpair : Integrable (fun x => u x*ut x) :=
    (hu.continuous.mul hut).integrable_of_hasCompactSupport hutcs.mul_left
  have hlow := (frozenWaveSlabEnergy_coercive hm hR hB hη hw hV hV0 hVB hVc i τ).1
  have hD := frozenWaveSlabEnergy_hasDerivAt hm hR hB hw hV hV0 hVB hVc η i ht
  rw [hD.deriv]
  exact waveEnergy_pairing_rate_bound hR hη hLambda huSq htSq hpair hlow

private theorem closedInterval_exp_growth {E : ℝ → ℝ} {a b K : ℝ}
    (hab : a ≤ b) (hE : ContinuousOn E (Icc a b))
    (hd : ∀ t ∈ Ioo a b, DifferentiableAt ℝ E t)
    (hle : ∀ t ∈ Ioo a b, deriv E t ≤ K*E t) :
    E b ≤ Real.exp (K*(b-a))*E a := by
  let F (t : ℝ) := Real.exp (-K*t)*E t
  have hFc : ContinuousOn F (Icc a b) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hE
  have hD (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt F (Real.exp (-K*t)*(deriv E t-K*E t)) t := by
    have h1 : HasDerivAt (fun x : ℝ => -K*x) (-K) t := by
      simpa only [id_eq,mul_one] using (hasDerivAt_id t).const_mul (-K)
    have h := h1.exp.fun_mul (hd t ht).hasDerivAt
    convert h using 1
    ring
  have hAnti : AntitoneOn F (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b) hFc
    · rw [interior_Icc]
      exact fun t ht => (hD t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(hD t ht).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hle t ht))
  have hF := hAnti ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hab
  have hExp : Real.exp (K*b)*Real.exp (-K*b) = 1 := by
    rw [← Real.exp_add, show K*b+(-K*b)=0 by ring, Real.exp_zero]
  calc
    E b = Real.exp (K*b)*F b := by dsimp [F]; rw [← mul_assoc,hExp,one_mul]
    _ ≤ Real.exp (K*b)*F a := mul_le_mul_of_nonneg_left hF (Real.exp_pos _).le
    _ = Real.exp (K*(b-a))*E a := by
      dsimp [F]
      rw [← mul_assoc,← Real.exp_add,show K*b+(-K*a)=K*(b-a) by ring]

/-- The closed-slab energy growth bound (3.10) with the printed
exponent. Only derivatives in the open slab enter the proof. -/
theorem frozenWaveSlabEnergy_growth {m : ℕ} (hm : 0 < m) {R B η : ℝ}
    (hR : 0 < R) (hB : 0 ≤ B) (hη : 0 < η) {w : ℝ → ℝ} (hw : 0 ≤ w (1/(m : ℝ)))
    {V : UnitTime → ℝ → ℝ}
    (hV : Measurable (fun q : UnitTime × ℝ => V q.1 q.2))
    (hV0 : ∀ t x, 0 ≤ V t x) (hVB : ∀ t x, V t x ≤ B)
    (hVc : ∀ t, ContDiff ℝ 1 (V t)) (i : Fin m) :
    let E := frozenWaveSlabEnergy m hm w V R η i
    E (((i.val+1 : ℕ) : ℝ)/(m : ℝ)) ≤
      Real.exp (2*R*(1/(m : ℝ))*Real.sqrt (spatialLambda (frozenWaveBlock m w V i)+η))*
        E (waveBlockStart m i).val := by
  dsimp only
  let E := frozenWaveSlabEnergy m hm w V R η i
  let a := (waveBlockStart m i).val
  let b := (((i.val+1 : ℕ) : ℝ)/(m : ℝ))
  let k := Real.sqrt (spatialLambda (frozenWaveBlock m w V i)+η)
  have hmp : 0 < (m : ℝ) := by exact_mod_cast hm
  have hba : b-a=1/(m : ℝ) := by
    dsimp [a,b,waveBlockStart]
    rw [Nat.cast_add,Nat.cast_one]
    ring
  have hab : a ≤ b := by
    apply sub_nonneg.mp
    rw [hba]
    positivity
  have hb : b ≤ 1 := by
    apply (div_le_iff₀ hmp).mpr
    rw [one_mul]
    exact_mod_cast Nat.succ_le_of_lt i.isLt
  have ha : 0 ≤ a := (waveBlockStart m i).property.1
  have hc := (frozenWaveSlabEnergy_continuousOn hm hR hB hw hV hV0 hVB hVc η i).mono
    (Icc_subset_Icc ha hb)
  have h := closedInterval_exp_growth (E := E) (K := 2*R*k) hab hc
    (fun t ht => (frozenWaveSlabEnergy_hasDerivAt hm hR hB hw hV hV0 hVB hVc η i ht).differentiableAt)
    (fun t ht => let hh := frozenWaveSlabEnergy_deriv_le hm hR hB hη hw hV hV0 hVB hVc i ht
      hh.1.trans hh.2)
  rw [hba] at h
  have he : 2*R*k*(1/(m : ℝ)) = 2*R*(1/(m : ℝ))*k := by ring
  rw [he] at h
  exact h

end SWEColored
