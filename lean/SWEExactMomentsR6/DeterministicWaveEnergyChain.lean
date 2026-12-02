module

public import SWEExactMomentsR6.DeterministicWaveEnergyGrowth
import Mathlib.Tactic

/-!
Unqualified numbered references are to the deterministic wave note, arXiv:2611.38873v1.
-/

@[expose] public section
set_option autoImplicit false

open MeasureTheory Set Filter SWER6Amplitude
open scoped Topology BigOperators ContDiff

namespace SWEColored

private theorem abs_frozenWaveBlock_le {m : ℕ} {B : ℝ} {w : ℝ → ℝ}
    (hw : 0 ≤ w (1/(m : ℝ))) {V : UnitTime → ℝ → ℝ}
    (hV0 : ∀ t x, 0 ≤ V t x) (hVB : ∀ t x, V t x ≤ B) (i : Fin m) (x : ℝ) :
    |frozenWaveBlock m w V i x| ≤ B+w (1/(m : ℝ)) := by
  unfold frozenWaveBlock
  rw [abs_of_nonneg (add_nonneg (hV0 _ _) hw)]
  linarith [hVB (waveBlockStart m i) x]

private theorem energy_jump_of_bound {R η d : ℝ} (hd : 0 ≤ d)
    {W Z u ut ux : ℝ → ℝ}
    (hL : |spatialLambda Z-spatialLambda W| ≤ d) (hWZ : ∀ x, |Z x-W x| ≤ d)
    (hu : Integrable (fun x => (u x)^2))
    (hWi : Integrable (fun x => (2*spatialLambda W+η-W x)*(u x)^2))
    (hZi : Integrable (fun x => (2*spatialLambda Z+η-Z x)*(u x)^2))
    (hM : (∫ x, (u x)^2) ≤ waveSlabEnergy R η W u ut ux/η) :
    let E := waveSlabEnergy R η W u ut ux
    let E' := waveSlabEnergy R η Z u ut ux
    E' ≤ E+3*d*(∫ x, (u x)^2) ∧ E' ≤ (1+3*d/η)*E := by
  dsimp only
  have hpoint (x : ℝ) :
      (2*spatialLambda Z+η-Z x)*(u x)^2 ≤
        (2*spatialLambda W+η-W x)*(u x)^2+3*d*(u x)^2 := by
    have h := (abs_le.mp hL).2
    have hx := (abs_le.mp (hWZ x)).1
    calc
      _ ≤ (2*spatialLambda W+η-W x+3*d)*(u x)^2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ = _ := by ring
  have h := integral_mono hZi (hWi.add (hu.const_mul (3*d))) hpoint
  simp only [Pi.add_apply] at h
  rw [integral_add hWi (hu.const_mul _),integral_const_mul] at h
  have hE : waveSlabEnergy R η Z u ut ux ≤
      waveSlabEnergy R η W u ut ux+3*d*(∫ x, (u x)^2) := by
    unfold waveSlabEnergy
    linarith
  refine ⟨hE, hE.trans ?_⟩
  calc
    _ ≤ waveSlabEnergy R η W u ut ux+3*d*(waveSlabEnergy R η W u ut ux/η) :=
      add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hM (show 0 ≤ 3*d by positivity))
    _ = _ := by ring

/-- At the common interface of adjacent slabs, (3.11) bounds the
increase in energy by the modulus times the squared mass. -/
theorem frozenWaveSlabEnergy_jump {m : ℕ} (hm : 0 < m) {R B η : ℝ}
    (hR : 0 < R) (hB : 0 ≤ B) (hη : 0 < η) {w : ℝ → ℝ} (hw : 0 ≤ w (1/(m : ℝ)))
    {V : UnitTime → ℝ → ℝ}
    (hV : Measurable (fun q : UnitTime × ℝ => V q.1 q.2))
    (hV0 : ∀ t x, 0 ≤ V t x) (hVB : ∀ t x, V t x ≤ B)
    (hVc : ∀ t, ContDiff ℝ 1 (V t))
    (hdiff : ∀ t s x, |V t x-V s x| ≤ w |t.val-s.val|)
    {i j : Fin m} (hij : j.val = i.val+1) :
    let t := (waveBlockStart m j).val
    let E := frozenWaveSlabEnergy m hm w V R η i t
    let E' := frozenWaveSlabEnergy m hm w V R η j t
    E' ≤ E+3*w (1/(m : ℝ))*(∫ x, (frozenWaveAmbient m hm w V R t x)^2) ∧
      E' ≤ (1+3*w (1/(m : ℝ))/η)*E := by
  dsimp only
  let t := waveBlockStart m j
  let W (k : Fin m) := frozenWaveBlock m w V k
  let d := w (1/(m : ℝ))
  have hW (k : Fin m) : Continuous (W k) := (frozenWaveBlock_contDiff_one w hVc k).continuous
  have hWV (x : ℝ) : |W j x-W i x| ≤ d :=
    frozenWaveBlock_adjacent_abs_sub_le w hdiff hij x
  have hL := spatialLambda_lipschitz (W j) (W i) (B+d) (B+d) d (hW j).measurable
    (hW i).measurable (abs_frozenWaveBlock_le hw hV0 hVB j)
    (abs_frozenWaveBlock_le hw hV0 hVB i) hWV
  have hi := (frozenWaveSlabEnergy_integrable hm hR hB hw hV hV0 hVB hVc i t η).2.2
  have hj := (frozenWaveSlabEnergy_integrable hm hR hB hw hV hV0 hVB hVc j t η).2.2
  have hs := frozenWaveAmbient_energySections hm hR hB hw hV hV0 hVB
    (fun s => (hVc s).continuous) t
  have hu : Integrable (fun x => (frozenWaveAmbient m hm w V R t.val x)^2) :=
    (hs.1.continuous.memLp_of_hasCompactSupport (p := 2) hs.2.2.1).integrable_sq
  have hM := (frozenWaveSlabEnergy_coercive hm hR hB hη hw hV hV0 hVB hVc i t).2.1
  exact energy_jump_of_bound hw hL hWV hu hi hj hM

private theorem frozenWaveSlabEnergy_next {m : ℕ} (hm : 0 < m) {R B η : ℝ}
    (hR : 0 < R) (hB : 0 ≤ B) (hη : 0 < η) {w : ℝ → ℝ} (hw : 0 ≤ w (1/(m : ℝ)))
    {V : UnitTime → ℝ → ℝ}
    (hV : Measurable (fun q : UnitTime × ℝ => V q.1 q.2))
    (hV0 : ∀ t x, 0 ≤ V t x) (hVB : ∀ t x, V t x ≤ B)
    (hVc : ∀ t, ContDiff ℝ 1 (V t))
    (hdiff : ∀ t s x, |V t x-V s x| ≤ w |t.val-s.val|)
    {i j : Fin m} (hij : j.val = i.val+1) :
    frozenWaveSlabEnergy m hm w V R η j (waveBlockStart m j).val ≤
      (1+3*w (1/(m : ℝ))/η) *
      (Real.exp (2*R*(1/(m : ℝ))*Real.sqrt (spatialLambda (frozenWaveBlock m w V i)+η)) *
        frozenWaveSlabEnergy m hm w V R η i (waveBlockStart m i).val) := by
  have hg := frozenWaveSlabEnergy_growth hm hR hB hη hw hV hV0 hVB hVc i
  dsimp only at hg
  have he : (((i.val+1 : ℕ) : ℝ)/(m : ℝ)) = (waveBlockStart m j).val := by
    rw [← hij]
    rfl
  rw [he] at hg
  exact ((frozenWaveSlabEnergy_jump hm hR hB hη hw hV hV0 hVB hVc hdiff hij).2).trans
    (mul_le_mul_of_nonneg_left hg (by positivity))

private theorem energy_chain {n : ℕ} {A G : Fin (n+1) → ℝ} {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ i : Fin n, A i.succ ≤ d*(Real.exp (G i.castSucc)*A i.castSucc)) :
    A (Fin.last n) ≤ d^n*Real.exp (∑ i : Fin n, G i.castSucc)*A 0 := by
  induction n with
  | zero =>
    simp [show Fin.last 0 = 0 by rfl]
  | succ n ih =>
    let A' (i : Fin (n+1)) := A i.castSucc
    let G' (i : Fin (n+1)) := G i.castSucc
    have h' (i : Fin n) : A' i.succ ≤ d*(Real.exp (G' i.castSucc)*A' i.castSucc) := by
      exact h i.castSucc
    have hprev := ih (A := A') (G := G') h'
    have hstep := h (Fin.last n)
    change A (Fin.last (n+1)) ≤
      d*(Real.exp (G (Fin.last n).castSucc)*A' (Fin.last n)) at hstep
    refine hstep.trans ?_
    have hk := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hprev (Real.exp_pos (G (Fin.last n).castSucc)).le) hd
    refine hk.trans_eq ?_
    rw [Fin.sum_univ_castSucc,Real.exp_add,pow_succ]
    change _ = d^n*d*(Real.exp (∑ i : Fin n, G' i.castSucc)*
      Real.exp (G (Fin.last n).castSucc))*A' 0
    ring

/-- Iterating (3.10) and (3.11) up to the last right endpoint uses
exactly m slab estimates and m-1 jump estimates. -/
theorem frozenWaveSlabEnergy_at_one {m : ℕ} (hm : 0 < m) {R B η : ℝ}
    (hR : 0 < R) (hB : 0 ≤ B) (hη : 0 < η) {w : ℝ → ℝ} (hw : 0 ≤ w (1/(m : ℝ)))
    {V : UnitTime → ℝ → ℝ}
    (hV : Measurable (fun q : UnitTime × ℝ => V q.1 q.2))
    (hV0 : ∀ t x, 0 ≤ V t x) (hVB : ∀ t x, V t x ≤ B)
    (hVc : ∀ t, ContDiff ℝ 1 (V t))
    (hdiff : ∀ t s x, |V t x-V s x| ≤ w |t.val-s.val|) :
    let E := frozenWaveSlabEnergy m hm w V R η
    let e₀ : Fin m := ⟨0,hm⟩
    let eₘ : Fin m := ⟨m-1,by omega⟩
    E eₘ 1 ≤ E e₀ 0*(1+3*w (1/(m : ℝ))/η)^(m-1) *
      Real.exp (2*R*(1/(m : ℝ))*
        ∑ i : Fin m, Real.sqrt (spatialLambda (frozenWaveBlock m w V i)+η)) := by
  cases m with
  | zero => omega
  | succ n =>
    dsimp only
    let E := frozenWaveSlabEnergy (n+1) hm w V R η
    let A (i : Fin (n+1)) := E i (waveBlockStart (n+1) i).val
    let L (i : Fin (n+1)) := 2*R*(1/((n+1 : ℕ) : ℝ))*
      Real.sqrt (spatialLambda (frozenWaveBlock (n+1) w V i)+η)
    let d := 1+3*w (1/((n+1 : ℕ) : ℝ))/η
    have hstep (i : Fin n) : A i.succ ≤ d*(Real.exp (L i.castSucc)*A i.castSucc) :=
      frozenWaveSlabEnergy_next hm hR hB hη hw hV hV0 hVB hVc hdiff (i := i.castSucc) (j := i.succ) rfl
    have hstart := energy_chain (by dsimp [d]; positivity) hstep
    have hg := frozenWaveSlabEnergy_growth hm hR hB hη hw hV hV0 hVB hVc (Fin.last n)
    dsimp only at hg
    have hlast : ((((Fin.last n).val+1 : ℕ) : ℝ)/((n+1 : ℕ) : ℝ)) = 1 := by
      change ((n+1 : ℕ) : ℝ)/((n+1 : ℕ) : ℝ) = 1
      exact div_self (by positivity)
    rw [hlast] at hg
    have hA0 : A 0 = E ⟨0,hm⟩ 0 := by
      have hzero : (0 : Fin (n+1)) = ⟨0,hm⟩ := Fin.ext (by simp)
      have he : (waveBlockStart (n+1) ⟨0,hm⟩).val = 0 := by
        change (↑(0 : ℕ) : ℝ) / ↑(n+1) = 0
        simp
      simp only [A, hzero, he]
    have hsum : (∑ i : Fin (n+1), L i) =
        2*R*(1/((n+1 : ℕ) : ℝ))*
          ∑ i : Fin (n+1), Real.sqrt (spatialLambda (frozenWaveBlock (n+1) w V i)+η) := by
      simp only [L,Finset.mul_sum]
    have hindex : (⟨n+1-1,by omega⟩ : Fin (n+1)) = Fin.last n := by
      apply Fin.ext
      change n+1-1 = n
      omega
    rw [hindex]
    calc
      _ ≤ Real.exp (L (Fin.last n))*A (Fin.last n) := hg
      _ ≤ Real.exp (L (Fin.last n))*(d^n*Real.exp (∑ i : Fin n, L i.castSucc)*A 0) :=
        mul_le_mul_of_nonneg_left hstart (Real.exp_pos _).le
      _ = A 0*d^n*Real.exp (∑ i : Fin (n+1), L i) := by
        rw [Fin.sum_univ_castSucc,Real.exp_add]
        ring
      _ = _ := by rw [hA0,hsum]; simp [d,E]

/-- The scaled cutoff doubles as initial data. Its squared L² mass
scales by R+1 and the squared norm of its derivative by 1/(R+1). -/
theorem waveCutoffProfile_sq_scaling {R : ℝ} (hR : 0 < R) :
    (∫ x, (waveCutoffProfile R x)^2) =
      (R+1)*(∫ x : ℝ, (waveCutoffBump x)^2) ∧
    (∫ x, (deriv (waveCutoffProfile R) x)^2) =
      (∫ x : ℝ, (deriv (waveCutoffBump : ℝ → ℝ) x)^2)/(R+1) := by
  let r := (R+1)⁻¹
  have hr : 0 < r := inv_pos.mpr (by positivity)
  have hrinv : r⁻¹ = R+1 := inv_inv _
  have harg (x : ℝ) : x/(R+1) = r*x := by simp only [r,div_eq_mul_inv,mul_comm]
  have hder (x : ℝ) : deriv (waveCutoffProfile R) x =
      r*deriv (waveCutoffBump : ℝ → ℝ) (r*x) := by
    have hd : HasDerivAt (fun y : ℝ => r*y) r x := by
      simpa only [id_eq,mul_one] using (hasDerivAt_id x).const_mul r
    have hb : ContDiff ℝ ∞ (waveCutoffBump : ℝ → ℝ) := waveCutoffBump.contDiff
    have hh := ((hb.differentiable (by simp)) (r*x)).hasDerivAt.comp x hd
    have he : waveCutoffProfile R = fun y => waveCutoffBump (r*y) := by
      funext y
      rw [waveCutoffProfile,harg]
    rw [he]
    simpa only [Function.comp_def,mul_comm] using hh.deriv
  constructor
  · simp_rw [waveCutoffProfile,harg]
    rw [Measure.integral_comp_mul_left (fun x : ℝ => (waveCutoffBump x)^2) r,
      abs_of_pos (inv_pos.mpr hr),hrinv,smul_eq_mul]
  · simp_rw [hder,mul_pow]
    rw [integral_const_mul,
      Measure.integral_comp_mul_left (fun x : ℝ => (deriv (waveCutoffBump : ℝ → ℝ) x)^2) r,
      abs_of_pos (inv_pos.mpr hr),smul_eq_mul]
    rw [hrinv]
    dsimp [r]
    field_simp

private theorem frozenWaveAmbient_initial {m : ℕ} (hm : 0 < m) {R B : ℝ}
    (hR : 0 < R) (hB : 0 ≤ B) {w : ℝ → ℝ} (hw : 0 ≤ w (1/(m : ℝ)))
    {V : UnitTime → ℝ → ℝ}
    (hV : Measurable (fun q : UnitTime × ℝ => V q.1 q.2))
    (hV0 : ∀ t x, 0 ≤ V t x) (hVB : ∀ t x, V t x ≤ B)
    (hVc : ∀ t, Continuous (V t)) :
    let u := frozenWaveAmbient m hm w V R
    u 0 = waveCutoffProfile R ∧ (fun x => deriv (fun s => u s x) 0) = fun _ => 0 := by
  dsimp only
  constructor
  · funext x
    have he := frozenWaveAmbient_eq_solution hm hR hB hw hV hV0 hVB (⟨0,by simp⟩ : UnitTime) x
    exact he.trans (frozenWaveSolution_initialData hm hR hB hw hV hV0 hVB hVc x).1
  · funext x
    rw [(frozenWaveAmbient_firstDerivatives hm hR hB hw hV hV0 hVB hVc 0 x).2.deriv,
      waveConeEdge_eq_intervalIntegral _ _ (by simp),waveConeEdge_eq_intervalIntegral _ _ (by simp)]
    simp

/-- The initial energy has exactly the dependence on R of the
unscaled cutoff norms, hence is bounded by a fixed multiple of 1+R. -/
theorem frozenWaveSlabEnergy_initial_le {m : ℕ} (hm : 0 < m) {R B η : ℝ}
    (hR : 0 < R) (hB : 0 ≤ B) {w : ℝ → ℝ} (hw : 0 ≤ w (1/(m : ℝ)))
    {V : UnitTime → ℝ → ℝ}
    (hV : Measurable (fun q : UnitTime × ℝ => V q.1 q.2))
    (hV0 : ∀ t x, 0 ≤ V t x) (hVB : ∀ t x, V t x ≤ B)
    (hVc : ∀ t, ContDiff ℝ 1 (V t)) (i : Fin m) :
    let K := ∫ x, (deriv (waveCutoffBump : ℝ → ℝ) x)^2
    let M := ∫ x : ℝ, (waveCutoffBump x)^2
    let A := 2*B+2*w (1/(m : ℝ))+η
    let E := frozenWaveSlabEnergy m hm w V R η i 0
    E ≤ K/(R+1)+A*(R+1)*M ∧
      K/(R+1)+A*(R+1)*M ≤ (K+A*M)*(1+R) := by
  dsimp only
  let t : UnitTime := ⟨0,by simp⟩
  let W := frozenWaveBlock m w V i
  have hwc : Continuous W := (frozenWaveBlock_contDiff_one w hVc i).continuous
  have hW0 (x : ℝ) : 0 ≤ W x := add_nonneg (hV0 (waveBlockStart m i) x) hw
  have hLambda := spatialLambda_le W (B+w (1/(m : ℝ))) hwc.measurable
    (abs_frozenWaveBlock_le hw hV0 hVB i)
  have hinit := frozenWaveAmbient_initial hm hR hB hw hV hV0 hVB (fun t => (hVc t).continuous)
  dsimp only at hinit
  have hi := (frozenWaveSlabEnergy_integrable hm hR hB hw hV hV0 hVB hVc i t η).2.2
  change Integrable (fun x => (2*spatialLambda W+η-W x)*(frozenWaveAmbient m hm w V R 0 x)^2) at hi
  rw [hinit.1] at hi
  have hu := (frozenWaveAmbient_energySections hm hR hB hw hV hV0 hVB
    (fun t => (hVc t).continuous) t)
  have hu0 : Integrable (fun x => (frozenWaveAmbient m hm w V R 0 x)^2) :=
    (hu.1.continuous.memLp_of_hasCompactSupport (p := 2) hu.2.2.1).integrable_sq
  rw [hinit.1] at hu0
  let A := 2*B+2*w (1/(m : ℝ))+η
  have hI : (∫ x, (2*spatialLambda W+η-W x)*(waveCutoffProfile R x)^2) ≤
      A*(∫ x, (waveCutoffProfile R x)^2) := by
    rw [← integral_const_mul]
    exact integral_mono hi (hu0.const_mul A) (fun x =>
      mul_le_mul_of_nonneg_right (by dsimp [A]; linarith [hW0 x]) (sq_nonneg _))
  obtain ⟨hMass,hKin⟩ := waveCutoffProfile_sq_scaling hR
  constructor
  · unfold frozenWaveSlabEnergy
    dsimp only
    rw [hinit.1,hinit.2]
    unfold waveSlabEnergy
    simp only [zero_pow (by norm_num : 2 ≠ 0),integral_zero,mul_zero,zero_add]
    rw [hKin]
    have hI' := hI
    rw [hMass] at hI'
    linarith
  · let K := ∫ x, (deriv (waveCutoffBump : ℝ → ℝ) x)^2
    let M := ∫ x : ℝ, (waveCutoffBump x)^2
    change K/(R+1)+A*(R+1)*M ≤ (K+A*M)*(1+R)
    have hK : 0 ≤ K := integral_nonneg fun x => sq_nonneg _
    have hh := (div_le_self hK (by linarith : 1 ≤ R+1)).trans
      (le_mul_of_one_le_right hK (by linarith : 1 ≤ R+1))
    linarith [show K*(R+1)+A*(R+1)*M = (K+A*M)*(1+R) by ring]

/-- The half-line identity and point-trace estimate for a compactly
supported C¹ representative. All products in the estimate are integrable. -/
theorem compactSpatial_pointTrace {u : ℝ → ℝ}
    (hu : ContDiff ℝ 1 u) (hcs : HasCompactSupport u) :
    |u 0|^2 = 2*(∫ x in Iic (0 : ℝ), u x*deriv u x) ∧
    |u 0|^2 ≤ 2*Real.sqrt (∫ x, (u x)^2)*Real.sqrt (∫ x, (deriv u x)^2) := by
  have hd := (contDiff_one_iff_deriv.mp hu).2
  have hdu : MemLp (deriv u) 2 volume := hd.memLp_of_hasCompactSupport hcs.deriv
  have hup : MemLp u 2 volume := hu.continuous.memLp_of_hasCompactSupport hcs
  have hsq : HasCompactSupport (fun x => (u x)^2) := by
    simpa only [pow_two] using (show HasCompactSupport (fun x => u x*u x) from hcs.mul_right)
  have hFTC := hsq.integral_Iic_deriv_eq (hu.pow 2) 0
  have hder : deriv (fun x => (u x)^2) = fun x => 2*(u x*deriv u x) := by
    funext x
    have h := ((hu.differentiable (by simp) x).hasDerivAt.pow 2).deriv
    change deriv (u^2) x = _
    rw [h]
    norm_num
    ring
  rw [hder,integral_const_mul] at hFTC
  have hId : |u 0|^2 = 2*(∫ x in Iic (0 : ℝ), u x*deriv u x) := by
    rw [sq_abs]
    exact hFTC.symm
  refine ⟨hId,?_⟩
  have hi : Integrable (fun x => u x*deriv u x) :=
    (hu.continuous.mul hd).integrable_of_hasCompactSupport hcs.mul_right
  have hnormcs : HasCompactSupport (fun x => ‖u x‖*‖deriv u x‖) := hcs.norm.mul_right
  have hnorm : Integrable (fun x => ‖u x‖*‖deriv u x‖) :=
    (hu.continuous.norm.mul hd.norm).integrable_of_hasCompactSupport hnormcs
  have h1 : (∫ x in Iic (0 : ℝ), u x*deriv u x) ≤ ∫ x in Iic (0 : ℝ), ‖u x‖*‖deriv u x‖ :=
    integral_mono hi.integrableOn hnorm.integrableOn fun x => by
      rw [← norm_mul]
      exact le_abs_self _
  have h2 : (∫ x in Iic (0 : ℝ), ‖u x‖*‖deriv u x‖) ≤ ∫ x, ‖u x‖*‖deriv u x‖ :=
    setIntegral_le_integral hnorm (Eventually.of_forall fun x => by positivity)
  have hh : Real.HolderConjugate (2 : ℝ) 2 := Real.holderConjugate_iff.mpr (by norm_num)
  have h3 := integral_mul_norm_le_Lp_mul_Lq hh (by simpa using hup) (by simpa using hdu)
  simp only [Real.rpow_two,Real.norm_eq_abs,sq_abs,← Real.sqrt_eq_rpow] at h3
  rw [hId, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h1.trans (h2.trans h3)) (by norm_num)

private theorem energy_trace_constant {η E C A D : ℝ}
    (hη : 0 < η) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hA : A ≤ E/η) (hD : D ≤ (1+C/η)*E) :
    2*Real.sqrt A*Real.sqrt D ≤ (2*Real.sqrt (η+C)/η)*E := by
  calc
    _ ≤ 2*Real.sqrt (E/η)*Real.sqrt ((1+C/η)*E) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hA) (by norm_num)
      · exact Real.sqrt_le_sqrt hD
      · exact Real.sqrt_nonneg _
      · positivity
    _ = _ := by
      rw [mul_assoc,← Real.sqrt_mul (div_nonneg hE hη.le)]
      have he : E/η*((1+C/η)*E) = (η+C)*(E/η)^2 := by
        field_simp
      rw [he, Real.sqrt_mul (by linarith : 0 ≤ η+C),
        Real.sqrt_sq_eq_abs,abs_of_nonneg (div_nonneg hE hη.le)]
      ring

/-- The endpoint trace for the actual frozen solution, with the
factor multiplying the last-slab energy as printed in the note. -/
theorem frozenWaveSolution_pointTrace_energy {m : ℕ} (hm : 0 < m) {R B η : ℝ}
    (hR : 0 < R) (hB : 0 ≤ B) (hη : 0 < η) {w : ℝ → ℝ} (hw : 0 ≤ w (1/(m : ℝ)))
    {V : UnitTime → ℝ → ℝ}
    (hV : Measurable (fun q : UnitTime × ℝ => V q.1 q.2))
    (hV0 : ∀ t x, 0 ≤ V t x) (hVB : ∀ t x, V t x ≤ B)
    (hVc : ∀ t, ContDiff ℝ 1 (V t)) (i : Fin m) :
    let u := frozenWaveSolution m hm w V R (⟨1,by simp⟩ : UnitTime)
    |u 0|^2 = 2*(∫ x in Iic (0 : ℝ), u x*deriv u x) ∧
      |u 0|^2 ≤ 2*Real.sqrt (∫ x, (u x)^2)*Real.sqrt (∫ x, (deriv u x)^2) ∧
      |u 0|^2 ≤ (2*Real.sqrt (η+B+w (1/(m : ℝ)))/η)*frozenWaveSlabEnergy m hm w V R η i 1 := by
  dsimp only
  let t : UnitTime := ⟨1,by simp⟩
  let U := frozenWaveAmbient m hm w V R 1
  have he : U = frozenWaveSolution m hm w V R t :=
    funext (frozenWaveAmbient_eq_solution hm hR hB hw hV hV0 hVB t)
  rw [← he]
  have hs := frozenWaveAmbient_energySections hm hR hB hw hV hV0 hVB
    (fun s => (hVc s).continuous) t
  obtain ⟨hId,hTrace⟩ := compactSpatial_pointTrace hs.1 hs.2.2.1
  refine ⟨hId,hTrace,hTrace.trans ?_⟩
  have hE := (frozenWaveSlabEnergy_coercive hm hR hB hη hw hV hV0 hVB hVc i t).2
  have hmass : 0 ≤ ∫ x, (U x)^2 := integral_nonneg fun x => sq_nonneg _
  have hE0 : 0 ≤ frozenWaveSlabEnergy m hm w V R η i 1 := by
    have hh := (le_div_iff₀ hη).1 (hmass.trans hE.1)
    simpa only [zero_mul] using hh
  have h := energy_trace_constant hη (add_nonneg hB hw) hE0 hE.1 hE.2
  simpa only [add_assoc] using h

end SWEColored
