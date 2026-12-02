module

public import SWEExactMomentsR6.DeterministicWaveSlabDerivatives
public import SWEExactMomentsR4.SpatialRayleigh
import Mathlib.Tactic

/-!
Unqualified numbered references are to the deterministic wave note, arXiv:2611.38873v1.
-/

@[expose] public section
set_option autoImplicit false

open MeasureTheory Set Filter SWER6Amplitude
open scoped Topology

namespace SWEColored

/-- The wave equation on an open slab for the original frozen solution,
viewed as a function on ambient time and space via zero extension. -/
theorem frozenWaveSolution_slabWaveEquation {m : ℕ} (hm : 0 < m) {R B : ℝ}
    (hR : 0 < R) (hB : 0 ≤ B) {w : ℝ → ℝ} (hw : 0 ≤ w (1/(m : ℝ)))
    {V : UnitTime → ℝ → ℝ}
    (hV : Measurable (fun q : UnitTime × ℝ => V q.1 q.2))
    (hV0 : ∀ t x, 0 ≤ V t x) (hVB : ∀ t x, V t x ≤ B)
    (hVc : ∀ t, ContDiff ℝ 1 (V t)) (i : Fin m) {t : ℝ} (ht : t ∈ waveSlabTime m i) (x : ℝ) :
    let u := fun s y => extendUnitPotential (frozenWaveSolution m hm w V R) (s,y)
    DifferentiableAt ℝ (deriv (u t)) x ∧
    HasDerivAt (fun s => deriv (fun v => u v x) s)
      (R^2*(deriv (deriv (u t)) x + frozenWaveBlock m w V i x*u t x)) t := by
  intro u
  have he (s : ℝ) (hs : s ∈ waveSlabTime m i) :
      u s = frozenWaveAmbient m hm w V R s := by
    have h := waveSlabTime_subset hm i hs
    have hmem : s ∈ Icc (0 : ℝ) 1 := ⟨h.1.le,h.2.le⟩
    funext y
    simp only [u,extendUnitPotential,dite_eq_left hmem]
    exact (frozenWaveAmbient_eq_solution hm hR hB hw hV hV0 hVB ⟨s,hmem⟩ y).symm
  have ho : IsOpen (waveSlabTime m i) := isOpen_Ioo
  have h := waveSlabTime_subset hm i ht
  let τ : UnitTime := ⟨t,h.1.le,h.2.le⟩
  have htEq : frozenWaveAmbient m hm w V R t = frozenWaveSolution m hm w V R τ :=
    funext (frozenWaveAmbient_eq_solution hm hR hB hw hV hV0 hVB τ)
  constructor
  · rw [he t ht,htEq]
    exact (frozenWaveSolution_secondSpatialDerivative hm hR hB hw hV hV0 hVB hVc τ x).differentiableAt
  · rw [he t ht]
    have hd := (frozenWaveAmbient_slabSecondDerivatives hm hR hB hw hV hV0 hVB hVc i ht x).2.2
    apply hd.congr_of_eventuallyEq
    filter_upwards [ho.mem_nhds ht] with s hs
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [ho.mem_nhds hs] with v hv
    rw [he v hv]

/-- The initial displacement of the frozen wave is the prescribed
cutoff profile, and its initial time derivative is zero. -/
theorem frozenWaveSolution_initialData {m : ℕ} (hm : 0 < m) {R B : ℝ}
    (hR : 0 < R) (hB : 0 ≤ B) {w : ℝ → ℝ} (hw : 0 ≤ w (1/(m : ℝ)))
    {V : UnitTime → ℝ → ℝ}
    (hV : Measurable (fun q : UnitTime × ℝ => V q.1 q.2))
    (hV0 : ∀ t x, 0 ≤ V t x) (hVB : ∀ t x, V t x ≤ B)
    (hVc : ∀ t, Continuous (V t)) (x : ℝ) :
    frozenWaveSolution m hm w V R (⟨0,by simp⟩ : UnitTime) x = waveCutoffProfile R x ∧
    HasDerivWithinAt (fun s => extendUnitPotential (frozenWaveSolution m hm w V R) (s,x))
      0 (Icc 0 1) 0 := by
  let t : UnitTime := ⟨0,by simp⟩
  constructor
  · rw [(frozenWaveSolution_spec hm hR hB hw hV hV0 hVB).2.2 t x]
    simp [t,wavePositionFreeTerm,waveDuhamelStep]
  · have hd := (frozenWaveSolution_firstDerivatives hm hR hB hw hV hV0 hVB hVc t x).2
    rw [waveConeEdge_eq_intervalIntegral _ _ t.property,
      waveConeEdge_eq_intervalIntegral _ _ t.property] at hd
    simpa [t] using hd

/-- For all unit times the solution and its first partials vanish
outside the same bounded interval. The ambient time partial is the
one-sided partial of the solution at the two time endpoints. -/
theorem frozenWaveAmbient_firstPartials_zero_outside {m : ℕ} (hm : 0 < m) {R B : ℝ}
    (hR : 0 < R) (hB : 0 ≤ B) {w : ℝ → ℝ} (hw : 0 ≤ w (1/(m : ℝ)))
    {V : UnitTime → ℝ → ℝ}
    (hV : Measurable (fun q : UnitTime × ℝ => V q.1 q.2))
    (hV0 : ∀ t x, 0 ≤ V t x) (hVB : ∀ t x, V t x ≤ B)
    (hVc : ∀ t, Continuous (V t)) (t : UnitTime) (x : ℝ) (hx : 2*(R+1)+R < |x|) :
    let u := frozenWaveAmbient m hm w V R
    u t.val x = 0 ∧ deriv (u t.val) x = 0 ∧ deriv (fun s => u s x) t.val = 0 := by
  dsimp only
  have hz0 (s : UnitTime) : 2*(R+1)+R*s.val < |x| := by
    have hm' : R*s.val ≤ R := mul_le_of_le_one_right hR.le s.property.2
    linarith
  have he (s : UnitTime) : frozenWaveAmbient m hm w V R s.val = frozenWaveSolution m hm w V R s :=
    funext (frozenWaveAmbient_eq_solution hm hR hB hw hV hV0 hVB s)
  have hz (s : UnitTime) : frozenWaveAmbient m hm w V R s.val x = 0 := by
    rw [he s]
    exact freeWaveSolution_eq_zero_outside_expanded_interval hR _
      (waveCutoffProfile_zero_outside hR) s x (hz0 s)
  refine ⟨hz t,?_,?_⟩
  · rw [he t]
    unfold frozenWaveSolution
    simpa only [iteratedDeriv_one] using
      iteratedDeriv_freeWaveSolution_eq_zero_outside_expanded_interval hR _
        (waveCutoffProfile_zero_outside hR) t x (hz0 t) 1
  · have hd := (frozenWaveAmbient_firstDerivatives hm hR hB hw hV hV0 hVB hVc t.val x).2
    have hzero : HasDerivWithinAt (fun s => frozenWaveAmbient m hm w V R s x) 0 (Icc 0 1) t.val :=
      (hasDerivWithinAt_const t.val (Icc (0 : ℝ) 1) (0 : ℝ)).congr
        (fun s hs => hz ⟨s,hs⟩) (hz t)
    rw [hd.deriv]
    exact (uniqueDiffOn_Icc_zero_one t.val t.property).eq_deriv _ hd.hasDerivWithinAt hzero

private theorem compactSupport_sq {u : ℝ → ℝ} (h : HasCompactSupport u) :
    HasCompactSupport (fun x => (u x)^2) := by
  simpa only [pow_two] using (show HasCompactSupport (fun x => u x*u x) from h.mul_left)

/-- The quadratic-form bound from the actual spectral supremum for
a compactly supported C¹ spatial section, with arbitrary L² norm. -/
theorem spatialRayleigh_le_lambda_mul_sq_of_compactSupport {W u : ℝ → ℝ} {B : ℝ}
    (hW : Continuous W) (hWB : ∀ x, |W x| ≤ B)
    (hu : ContDiff ℝ 1 u) (hcs : HasCompactSupport u) :
    (∫ x, W x*(u x)^2) - (∫ x, (deriv u x)^2) ≤ spatialLambda W * ∫ x, (u x)^2 := by
  by_cases hz : u = fun _ => 0
  · simp [hz]
  have huSq : Integrable (fun x => (u x)^2) :=
    (hu.continuous.pow 2).integrable_of_hasCompactSupport (compactSupport_sq hcs)
  obtain ⟨x,hx⟩ : ∃ x, u x ≠ 0 := by
    by_contra! h
    exact hz (funext h)
  let A := ∫ x, (u x)^2
  have hA : 0 < A :=
    integral_pos_of_integrable_nonneg_nonzero (x := x) (hu.continuous.pow 2)
      huSq (fun x => sq_nonneg _) (pow_ne_zero _ hx)
  let c := (Real.sqrt A)⁻¹
  have hc : c^2*A = 1 := by
    dsimp [c]
    rw [inv_pow, Real.sq_sqrt hA.le, inv_mul_cancel₀ hA.ne']
  let g (x : ℝ) := c*u x
  have hg : ContDiff ℝ 1 g := contDiff_const.mul hu
  have hgc : HasCompactSupport g := hcs.mul_left
  have hgd (x : ℝ) : deriv g x = c*deriv u x := by
    exact (((hu.differentiable (by simp) x).hasDerivAt).const_mul c).deriv
  have hgg : Continuous (deriv g) := (contDiff_one_iff_deriv.mp hg).2
  have hweak : IsWeakSpatialDerivative g (deriv g) := by
    intro φ hφ hφc
    have hφ' : Continuous (deriv φ) := hφ.continuous_deriv (by simp)
    exact integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun x _ => ((hg.differentiable (by simp)) x).hasDerivAt)
      (fun x _ => ((hφ.differentiable (by simp)) x).hasDerivAt)
      ((hg.continuous.mul hφ').integrable_of_hasCompactSupport hgc.mul_right)
      ((hgg.mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left)
      ((hg.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hgc.mul_right)
  have hnorm : (∫ x, (g x)^2) = 1 := by
    simp_rw [g,mul_pow]
    rw [integral_const_mul]
    exact hc
  let f : SpatialTest :=
    ⟨g,deriv g,hg.continuous.memLp_of_hasCompactSupport hgc,
      hgg.memLp_of_hasCompactSupport hgc.deriv,hweak,hnorm⟩
  have hf : SWEExactMomentsR4.Variational.form volume f.value f.kinetic W ≤ spatialLambda W := by
    exact le_csSup (spatialRayleigh_bddAbove W B hW.measurable hWB) ⟨f,rfl⟩
  change (∫ x, W x*(g x)^2) - (∫ x, (deriv g x)^2) ≤ spatialLambda W at hf
  have hpot (x : ℝ) : W x*(g x)^2 = c^2*(W x*(u x)^2) := by dsimp [g]; ring
  simp_rw [hpot,hgd,mul_pow,integral_const_mul] at hf
  have hcpos : 0 < c^2 := sq_pos_of_pos (inv_pos.mpr (Real.sqrt_pos.2 hA))
  apply (mul_le_mul_iff_of_pos_left hcpos).mp
  calc
    c^2*((∫ x, W x*(u x)^2) - ∫ x, (deriv u x)^2) ≤ spatialLambda W := by
      rw [mul_sub]
      exact hf
    _ = c^2*(spatialLambda W*A) := by rw [mul_left_comm, hc, mul_one]

/-- The energy (3.6) of a spatial section on one frozen slab. -/
noncomputable def waveSlabEnergy (R η : ℝ) (W u ut ux : ℝ → ℝ) : ℝ :=
  (1/R^2)*(∫ x, (ut x)^2) + (∫ x, (ux x)^2) +
    ∫ x, (2*spatialLambda W+η-W x)*(u x)^2

/-- The three terms in the slab energy have finite integrals for
continuous sections of common compact spatial support. -/
theorem waveSlabEnergy_integrable {W u ut ux : ℝ → ℝ} (η : ℝ)
    (hW : Continuous W) (hu : Continuous u) (ht : Continuous ut) (hx : Continuous ux)
    (huc : HasCompactSupport u) (htc : HasCompactSupport ut) (hxc : HasCompactSupport ux) :
    Integrable (fun x => (ut x)^2) ∧ Integrable (fun x => (ux x)^2) ∧
      Integrable (fun x => (2*spatialLambda W+η-W x)*(u x)^2) := by
  exact ⟨(ht.pow 2).integrable_of_hasCompactSupport (compactSupport_sq htc),
    (hx.pow 2).integrable_of_hasCompactSupport (compactSupport_sq hxc),
    ((continuous_const.sub hW).mul (hu.pow 2)).integrable_of_hasCompactSupport
      (compactSupport_sq huc).mul_left⟩

/-- The coercivity and the mass and spatial-gradient estimates
(3.7)–(3.9), including when the slab spectral value is zero. -/
theorem waveSlabEnergy_coercive {R η B : ℝ} (hR : 0 < R) (hη : 0 < η)
    {W u ut : ℝ → ℝ} (hW : Continuous W) (hW0 : ∀ x, 0 ≤ W x)
    (hWB : ∀ x, |W x| ≤ B) (hu : ContDiff ℝ 1 u)
    (huc : HasCompactSupport u) :
    let E := waveSlabEnergy R η W u ut (deriv u)
    (1/R^2)*(∫ x, (ut x)^2) + (spatialLambda W+η)*(∫ x, (u x)^2) ≤ E ∧
    (∫ x, (u x)^2) ≤ E/η ∧
    (∫ x, (deriv u x)^2) ≤ (1+B/η)*E := by
  dsimp only
  let E := waveSlabEnergy R η W u ut (deriv u)
  let A := ∫ x, (u x)^2
  let D := ∫ x, (deriv u x)^2
  let V := ∫ x, W x*(u x)^2
  let T := (1/R^2)*(∫ x, (ut x)^2)
  let lam := spatialLambda W
  have hA : 0 ≤ A := integral_nonneg fun x => sq_nonneg _
  have hT : 0 ≤ T := mul_nonneg (by positivity) (integral_nonneg fun x => sq_nonneg _)
  have hB : 0 ≤ B := (abs_nonneg (W 0)).trans (hWB 0)
  have hlam : 0 ≤ lam := spatialLambda_nonneg W B hW.measurable hWB hW0
  have hform : V-D ≤ lam*A := spatialRayleigh_le_lambda_mul_sq_of_compactSupport hW hWB hu huc
  have hAint : Integrable (fun x => (u x)^2) :=
    (hu.continuous.pow 2).integrable_of_hasCompactSupport (compactSupport_sq huc)
  have hVint : Integrable (fun x => W x*(u x)^2) :=
    (hW.mul (hu.continuous.pow 2)).integrable_of_hasCompactSupport (compactSupport_sq huc).mul_left
  have hV : V ≤ B*A := by
    dsimp [V,A]
    rw [← integral_const_mul]
    exact integral_mono hVint (hAint.const_mul B) fun x =>
      mul_le_mul_of_nonneg_right ((le_abs_self (W x)).trans (hWB x)) (sq_nonneg _)
  have hId : E = T+D+(2*lam+η)*A-V := by
    change T+D+(∫ x, (2*lam+η-W x)*(u x)^2) = _
    simp_rw [sub_mul]
    rw [integral_sub (hAint.const_mul _) hVint, integral_const_mul]
    ring
  have hlower : T+(lam+η)*A ≤ E := by linarith [hId,hform]
  have hmass : A ≤ E/η := by
    apply (le_div_iff₀ hη).mpr
    nlinarith [mul_nonneg hlam hA]
  have hupper : D ≤ (1+B/η)*E := by
    have hnonneg : 0 ≤ (2*lam+η)*A := mul_nonneg (by linarith) hA
    have hBV := mul_le_mul_of_nonneg_left hmass hB
    calc
      D ≤ E+V := by linarith [hId]
      _ ≤ E+B*(E/η) := by linarith [hV.trans hBV]
      _ = (1+B/η)*E := by ring
  exact ⟨hlower,hmass,hupper⟩

/-- The energy of the frozen solution with the potential fixed to the
i-th slab. Time is a real variable for differentiation on that slab. -/
noncomputable def frozenWaveSlabEnergy (m : ℕ) (hm : 0 < m)
    (w : ℝ → ℝ) (V : UnitTime → ℝ → ℝ) (R η : ℝ) (i : Fin m) (t : ℝ) : ℝ :=
  let u := frozenWaveAmbient m hm w V R
  waveSlabEnergy R η (frozenWaveBlock m w V i) (u t)
    (fun x => deriv (fun s => u s x) t) (deriv (u t))

private theorem hasCompactSupport_of_zero_outside_interval {f : ℝ → ℝ} {L : ℝ}
    (h : ∀ x, L < |x| → f x = 0) : HasCompactSupport f := by
  apply (isCompact_Icc (a := -L) (b := L)).of_isClosed_subset isClosed_closure
  apply closure_minimal _ isClosed_Icc
  intro x hx
  exact abs_le.mp (le_of_not_gt fun hL => hx (h x hL))

private theorem energySections_of_regular {u : ℝ → ℝ → ℝ} (t L : ℝ)
    (hU : ContDiff ℝ 1 (fun q : ℝ × ℝ => u q.1 q.2))
    (hT : Continuous (fun q : ℝ × ℝ => deriv (fun s => u s q.2) q.1))
    (hz : ∀ x, L < |x| → u t x = 0 ∧ deriv (u t) x = 0 ∧ deriv (fun s => u s x) t = 0) :
    ContDiff ℝ 1 (u t) ∧ Continuous (fun x => deriv (fun s => u s x) t) ∧
      HasCompactSupport (u t) ∧ HasCompactSupport (deriv (u t)) ∧
      HasCompactSupport (fun x => deriv (fun s => u s x) t) := by
  have hp : ContDiff ℝ 1 (fun x : ℝ => (t,x)) := contDiff_const.prodMk contDiff_id
  exact ⟨hU.comp hp, hT.comp hp.continuous,
    hasCompactSupport_of_zero_outside_interval (fun x hx => (hz x hx).1),
    hasCompactSupport_of_zero_outside_interval (fun x hx => (hz x hx).2.1),
    hasCompactSupport_of_zero_outside_interval (fun x hx => (hz x hx).2.2)⟩

/-- On the closed unit time interval, each frozen solution section is
C¹ and the solution and its two first partials have compact support. -/
theorem frozenWaveAmbient_energySections {m : ℕ} (hm : 0 < m) {R B : ℝ}
    (hR : 0 < R) (hB : 0 ≤ B) {w : ℝ → ℝ} (hw : 0 ≤ w (1/(m : ℝ)))
    {V : UnitTime → ℝ → ℝ}
    (hV : Measurable (fun q : UnitTime × ℝ => V q.1 q.2))
    (hV0 : ∀ t x, 0 ≤ V t x) (hVB : ∀ t x, V t x ≤ B)
    (hVc : ∀ t, Continuous (V t)) (t : UnitTime) :
    let u := frozenWaveAmbient m hm w V R
    ContDiff ℝ 1 (u t.val) ∧ Continuous (fun x => deriv (fun s => u s x) t.val) ∧
      HasCompactSupport (u t.val) ∧ HasCompactSupport (deriv (u t.val)) ∧
      HasCompactSupport (fun x => deriv (fun s => u s x) t.val) := by
  dsimp only
  obtain ⟨u,he⟩ : ∃ u : ℝ → ℝ → ℝ, u = frozenWaveAmbient m hm w V R := ⟨_,rfl⟩
  rw [← he]
  have hU := frozenWaveAmbient_contDiff_one hm hR hB hw hV hV0 hVB hVc
  have hT := (frozenWaveAmbient_continuous_firstPartials hm hR hB hw hV hV0 hVB hVc).2
  rw [← he] at hU hT
  have hz (x : ℝ) (hx : 2*(R+1)+R < |x|) :
      u t.val x = 0 ∧ deriv (u t.val) x = 0 ∧ deriv (fun s => u s x) t.val = 0 := by
    rw [he]
    exact frozenWaveAmbient_firstPartials_zero_outside hm hR hB hw hV hV0 hVB hVc t x hx
  exact energySections_of_regular t.val (2*(R+1)+R) hU hT hz

/-- The coercivity estimates apply to the frozen solution at every
unit time, including both ends of every slab. -/
theorem frozenWaveSlabEnergy_coercive {m : ℕ} (hm : 0 < m) {R B η : ℝ}
    (hR : 0 < R) (hB : 0 ≤ B) (hη : 0 < η) {w : ℝ → ℝ} (hw : 0 ≤ w (1/(m : ℝ)))
    {V : UnitTime → ℝ → ℝ}
    (hV : Measurable (fun q : UnitTime × ℝ => V q.1 q.2))
    (hV0 : ∀ t x, 0 ≤ V t x) (hVB : ∀ t x, V t x ≤ B)
    (hVc : ∀ t, ContDiff ℝ 1 (V t)) (i : Fin m) (t : UnitTime) :
    let u := frozenWaveAmbient m hm w V R
    let W := frozenWaveBlock m w V i
    let E := frozenWaveSlabEnergy m hm w V R η i t.val
    (1/R^2)*(∫ x, (deriv (fun s => u s x) t.val)^2) +
      (spatialLambda W+η)*(∫ x, (u t.val x)^2) ≤ E ∧
    (∫ x, (u t.val x)^2) ≤ E/η ∧
    (∫ x, (deriv (u t.val) x)^2) ≤ (1+(B+w (1/(m : ℝ)))/η)*E := by
  dsimp only
  have hW := (frozenWaveBlock_contDiff_one w hVc i).continuous
  have hW0 (x : ℝ) : 0 ≤ frozenWaveBlock m w V i x :=
    add_nonneg (hV0 (waveBlockStart m i) x) hw
  have hWB (x : ℝ) : |frozenWaveBlock m w V i x| ≤ B+w (1/(m : ℝ)) := by
    rw [abs_of_nonneg (hW0 x)]
    unfold frozenWaveBlock
    linarith [hVB (waveBlockStart m i) x]
  obtain ⟨hU,_,hUc,_,_⟩ := frozenWaveAmbient_energySections hm hR hB hw hV hV0 hVB
    (fun s => (hVc s).continuous) t
  exact waveSlabEnergy_coercive hR hη hW hW0 hWB hU hUc

/-- Each integral in (3.6) for the actual frozen solution is finite
at every unit time. -/
theorem frozenWaveSlabEnergy_integrable {m : ℕ} (hm : 0 < m) {R B : ℝ}
    (hR : 0 < R) (hB : 0 ≤ B) {w : ℝ → ℝ} (hw : 0 ≤ w (1/(m : ℝ)))
    {V : UnitTime → ℝ → ℝ}
    (hV : Measurable (fun q : UnitTime × ℝ => V q.1 q.2))
    (hV0 : ∀ t x, 0 ≤ V t x) (hVB : ∀ t x, V t x ≤ B)
    (hVc : ∀ t, ContDiff ℝ 1 (V t)) (i : Fin m) (t : UnitTime) (η : ℝ) :
    let u := frozenWaveAmbient m hm w V R
    let W := frozenWaveBlock m w V i
    Integrable (fun x => (deriv (fun s => u s x) t.val)^2) ∧
    Integrable (fun x => (deriv (u t.val) x)^2) ∧
    Integrable (fun x => (2*spatialLambda W+η-W x)*(u t.val x)^2) := by
  dsimp only
  have hW := (frozenWaveBlock_contDiff_one w hVc i).continuous
  obtain ⟨hU,hT,hUc,hXc,hTc⟩ := frozenWaveAmbient_energySections hm hR hB hw hV hV0 hVB
    (fun s => (hVc s).continuous) t
  exact waveSlabEnergy_integrable η hW hU.continuous hT (contDiff_one_iff_deriv.mp hU).2 hUc hTc hXc

end SWEColored
