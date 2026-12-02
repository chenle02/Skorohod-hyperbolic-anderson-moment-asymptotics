module

public import SWEExactMomentsR6.DeterministicWaveWeakDirichlet
public import SWEExactMomentsR6.WaveUniformLower
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic

/-!
Unqualified numbered references are to the deterministic wave note, arXiv:2611.38873v1.
-/

@[expose] public section
set_option autoImplicit false

open MeasureTheory Set Filter SWER6Amplitude
open scoped Topology BigOperators

namespace SWEColored

private theorem waveLogRate_eventually_nonneg {B : ℝ} {w : ℝ → ℝ}
    {V : UnitTime → ℝ → ℝ} (hV : WavePotentialHypA B w V) :
    ∀ᶠ R : ℝ in atTop,
      0 ≤ (1/R)*Real.log (deterministicWaveEndpoint R V (⟨1,by simp⟩ : UnitTime) 0) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  exact mul_nonneg (by positivity)
    (Real.log_nonneg (deterministicWaveEndpoint_one_le hR V ⟨1,by simp⟩ 0 hV.nonneg))

/-- The projected lower bound at fixed time partition and fixed
spatial interval, after taking the radius liminf. -/
theorem waveEndpoint_liminf_ge_partition {B L : ℝ} (hB : 0 < B) (hL : 0 < L)
    {m : ℕ} (hm : 2 ≤ m) {w : ℝ → ℝ} {V : UnitTime → ℝ → ℝ}
    (hw : WaveTimeModulus w) (hV : WavePotentialHypA B w V) :
    (1/(m : ℝ))*∑ i : Fin (m-1), waveLowerBlockRate m (waveLowerBlockIndex m i) L w V ≤
      liminf (fun R : ℝ =>
        (1/R)*Real.log (deterministicWaveEndpoint R V (⟨1,by simp⟩ : UnitTime) 0)) atTop := by
  obtain ⟨C,hC,hLower⟩ := waveEndpoint_lower_of_partition hL hm hw hV
  let S := (1/(m : ℝ))*∑ i : Fin (m-1), waveLowerBlockRate m (waveLowerBlockIndex m i) L w V
  have hUpper := (deterministicWaveEndpoint_limsup_le_phi hB hw hV).1
  have hT : Tendsto (fun R : ℝ => (1/R)*Real.log C+S) atTop (𝓝 S) := by
    have h := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).mul_const (Real.log C)).add_const S
    simpa only [one_div,zero_mul,zero_add] using h
  change S ≤ _
  rw [← hT.liminf_eq]
  refine liminf_le_liminf ?_ hT.isBoundedUnder_ge hUpper.isCoboundedUnder_ge
  filter_upwards [eventually_ge_atTop (L/(1/(m : ℝ))),eventually_gt_atTop (0 : ℝ)] with R hR hRp
  have h := Real.log_le_log (mul_pos hC (Real.exp_pos _)) (hLower R hR)
  rw [Real.log_mul hC.ne' (Real.exp_pos _).ne',Real.log_exp,mul_assoc] at h
  change Real.log C+R*S ≤
    Real.log (deterministicWaveEndpoint R V (⟨1,by simp⟩ : UnitTime) 0) at h
  have hh := mul_le_mul_of_nonneg_left h (one_div_pos.mpr hRp).le
  have he : (1/R)*(Real.log C+R*S) = (1/R)*Real.log C+S := by
    field_simp
  rwa [he] at hh

/-- The lower-bound mean after spatial exhaustion, with the last
time block omitted and the left-endpoint potentials unshifted. -/
noncomputable def waveLowerBlockSpectralMean (m : ℕ) (w : ℝ → ℝ) (V : UnitTime → ℝ → ℝ) : ℝ :=
  (1/(m : ℝ))*∑ i : Fin (m-1),
    Real.sqrt (max (spatialLambda (V (waveBlockStart m (waveLowerBlockIndex m i)))-w (1/(m : ℝ))) 0)

/-- At a fixed time partition, the interval rates converge to the
whole-line block rates as the spatial half-length tends to infinity. -/
theorem waveLowerBlockRates_tendsto_spectralMean {B : ℝ} {w : ℝ → ℝ}
    {V : UnitTime → ℝ → ℝ} (hV : WavePotentialHypA B w V) (m : ℕ) :
    Tendsto (fun L : ℝ =>
      (1/(m : ℝ))*∑ i : Fin (m-1), waveLowerBlockRate m (waveLowerBlockIndex m i) L w V)
      atTop (𝓝 (waveLowerBlockSpectralMean m w V)) := by
  unfold waveLowerBlockSpectralMean
  apply Tendsto.const_mul
  refine tendsto_finsetSum Finset.univ fun i _ => ?_
  let t := waveBlockStart m (waveLowerBlockIndex m i)
  have hB (x : ℝ) : |V t x| ≤ B := by
    rw [abs_of_nonneg (hV.nonneg t x)]
    exact hV.bounded t x
  have hL := waveIntervalLambda_tendsto_spatialLambda (hV.contDiffSpace t).continuous.measurable hB
  exact Real.continuous_sqrt.continuousAt.tendsto.comp
    ((hL.sub_const (w (1/(m : ℝ)))).max tendsto_const_nhds)

/-- The fixed-mesh lower bound after sending the spatial half-length
to infinity over the finitely many active blocks. -/
theorem waveEndpoint_liminf_ge_spectralMean {B : ℝ} (hB : 0 < B)
    {m : ℕ} (hm : 2 ≤ m) {w : ℝ → ℝ} {V : UnitTime → ℝ → ℝ}
    (hw : WaveTimeModulus w) (hV : WavePotentialHypA B w V) :
    waveLowerBlockSpectralMean m w V ≤
      liminf (fun R : ℝ =>
        (1/R)*Real.log (deterministicWaveEndpoint R V (⟨1,by simp⟩ : UnitTime) 0)) atTop := by
  apply le_of_tendsto (waveLowerBlockRates_tendsto_spectralMean hV m)
  exact (eventually_gt_atTop (0 : ℝ)).mono fun _ hL =>
    waveEndpoint_liminf_ge_partition hB hL hm hw hV

/-- Subtracting b from a before taking its positive part costs at
most the square root of b in the square-root rate. -/
theorem sub_sqrt_le_sqrt_posPart {a b : ℝ} (hb : 0 ≤ b) :
    Real.sqrt a-Real.sqrt b ≤ Real.sqrt (max (a-b) 0) := by
  apply sub_le_iff_le_add.mpr
  exact sqrt_le_add_sqrt_of_le_add (le_max_right _ _) hb
    (by linarith [le_max_left (a-b) (0 : ℝ)])

private theorem waveMesh_mem_closed {m : ℕ} (hm : 0 < m) :
    1/(m : ℝ) ∈ Icc (0 : ℝ) 1 := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  exact ⟨by positivity,(div_le_one₀ hm').2 (by exact_mod_cast hm)⟩

private theorem waveLowerBlock_sqrt_le {B : ℝ} {m : ℕ} (hm : 0 < m) {w : ℝ → ℝ}
    {V : UnitTime → ℝ → ℝ} (hw : WaveTimeModulus w) (hV : WavePotentialHypA B w V)
    (i : Fin m) (t : UnitTime)
    (ht : t.val ∈ Icc (waveBlockStart m i).val (((i.val+1 : ℕ) : ℝ)/(m : ℝ))) :
    Real.sqrt (spatialLambda (V t))-Real.sqrt (2*w (1/(m : ℝ))) ≤
      Real.sqrt (max (spatialLambda (V (waveBlockStart m i))-w (1/(m : ℝ))) 0) := by
  let s := waveBlockStart m i
  let d := w (1/(m : ℝ))
  have hd : 0 ≤ d := hw.nonneg _ (waveMesh_mem_closed hm)
  have hB (u : UnitTime) (x : ℝ) : |V u x| ≤ B := by
    rw [abs_of_nonneg (hV.nonneg u x)]
    exact hV.bounded u x
  have hM (u : UnitTime) : Measurable (V u) := (hV.contDiffSpace u).continuous.measurable
  have hh := spatialLambda_lipschitz (V t) (V s) B B d (hM t) (hM s) (hB t) (hB s)
    (waveBlockStart_variation_le hm hw hV i t ht)
  have hgap := (abs_le.mp hh).2
  refine (sub_sqrt_le_sqrt_posPart (b := 2*d) (by positivity)).trans ?_
  exact Real.sqrt_le_sqrt (max_le_max (by linarith) le_rfl)

private theorem wavePartition_active_add_last {m : ℕ} (hm : 0 < m) (J : Fin m → ℝ) :
    (∑ i : Fin (m-1), J (waveLowerBlockIndex m i)) + J ⟨m-1,by omega⟩ =
      ∑ i : Fin m, J i := by
  cases m with
  | zero => omega
  | succ n =>
    rw [Fin.sum_univ_castSucc]
    rfl

/-- The whole-line active block mean is bounded below by Φ, up to
the modulus error on the active blocks and the omitted last block. -/
theorem phi_sub_mesh_errors_le_waveLowerBlockSpectralMean {B : ℝ}
    {m : ℕ} (hm : 2 ≤ m) {w : ℝ → ℝ} {V : UnitTime → ℝ → ℝ}
    (hw : WaveTimeModulus w) (hV : WavePotentialHypA B w V) :
    spatialPhi V-(1/(m : ℝ))*Real.sqrt B-
      (1-1/(m : ℝ))*Real.sqrt (2*w (1/(m : ℝ))) ≤ waveLowerBlockSpectralMean m w V := by
  let h := 1/(m : ℝ)
  let e := Real.sqrt (2*w h)
  let F (s : ℝ) := Real.sqrt (spatialLambda (V (waveClampedTime s)))
  let J (i : Fin m) := ∫ s in (waveBlockStart m i).val..(waveBlockEnd m i).val, F s
  let A (i : Fin m) := Real.sqrt (max (spatialLambda (V (waveBlockStart m i))-w h) 0)
  have hm0 : 0 < m := by omega
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm0
  have hF0 (t : UnitTime) : F t.val = Real.sqrt (spatialLambda (V t)) := by
    simp only [F,waveClampedTime_coe]
  have hFi : IntegrableOn F (Icc (0 : ℝ) 1) := by
    unfold IntegrableOn
    rw [← map_comap_subtype_coe measurableSet_Icc]
    exact (MeasurableEmbedding.subtype_coe measurableSet_Icc).integrable_map_iff.mpr
      (by simpa only [Function.comp_def,hF0] using hV.phi_integrable hw)
  have hPhi : (∫ t in (0 : ℝ)..1, F t) = spatialPhi V := by
    rw [intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc,
      ← integral_subtype_comap measurableSet_Icc]
    exact integral_congr_ae (Eventually.of_forall hF0)
  have hWidth (i : Fin m) :
      (waveBlockEnd m i).val-(waveBlockStart m i).val=h := waveBlockEnd_sub_start i
  have horder (i : Fin m) : (waveBlockStart m i).val ≤ (waveBlockEnd m i).val := by
    apply sub_nonneg.mp
    rw [hWidth]
    dsimp [h]
    positivity
  have hJintegrable (i : Fin m) :
      IntervalIntegrable F volume (waveBlockStart m i).val (waveBlockEnd m i).val := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (horder i)]
    exact hFi.mono_set fun t ht =>
      ⟨(waveBlockStart m i).property.1.trans ht.1.le, ht.2.trans (waveBlockEnd m i).property.2⟩
  have hA (i : Fin m) : J i ≤ h*A i+h*e := by
    have hpoint (s : ℝ) (hs : s ∈ Icc (waveBlockStart m i).val (waveBlockEnd m i).val) :
        F s-e ≤ A i := by
      let t : UnitTime := ⟨s,(waveBlockStart m i).property.1.trans hs.1,
        hs.2.trans (waveBlockEnd m i).property.2⟩
      rw [show s=t.val from rfl,hF0]
      exact waveLowerBlock_sqrt_le hm0 hw hV i t hs
    have hi := hJintegrable i
    have hM := intervalIntegral.integral_mono_on (horder i)
      (hi.sub intervalIntegrable_const) intervalIntegrable_const hpoint
    rw [intervalIntegral.integral_sub hi intervalIntegrable_const,
      intervalIntegral.integral_const,intervalIntegral.integral_const,hWidth,smul_eq_mul,smul_eq_mul] at hM
    change J i-h*e ≤ h*A i at hM
    linarith
  have hJupper (i : Fin m) : J i ≤ h*Real.sqrt B := by
    have hpoint (s : ℝ) (hs : s ∈ Icc (waveBlockStart m i).val (waveBlockEnd m i).val) :
        F s ≤ Real.sqrt B := by
      let t : UnitTime := ⟨s,(waveBlockStart m i).property.1.trans hs.1,
        hs.2.trans (waveBlockEnd m i).property.2⟩
      rw [show s=t.val from rfl,hF0]
      apply Real.sqrt_le_sqrt
      exact spatialLambda_le (V t) B (hV.contDiffSpace t).continuous.measurable (fun x => by
        rw [abs_of_nonneg (hV.nonneg t x)]
        exact hV.bounded t x)
    have hM := intervalIntegral.integral_mono_on (horder i)
      (hJintegrable i) intervalIntegrable_const hpoint
    rw [intervalIntegral.integral_const,hWidth,smul_eq_mul] at hM
    exact hM
  have hPart : (∑ i : Fin m, J i)=spatialPhi V :=
    (integral_wavePartition hm0 hFi).trans hPhi
  let j : Fin m := ⟨m-1,by omega⟩
  have hSplit : (∑ i : Fin (m-1), J (waveLowerBlockIndex m i))+J j=spatialPhi V :=
    (wavePartition_active_add_last hm0 J).trans hPart
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (m-1)))) fun i _ =>
    hA (waveLowerBlockIndex m i)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul] at hs
  have hMul : ((m-1 : ℕ) : ℝ)*(h*e)=(1-h)*e := by
    rw [Nat.cast_sub (show 1 ≤ m by omega),Nat.cast_one]
    unfold h
    field_simp
  rw [hMul] at hs
  change spatialPhi V-h*Real.sqrt B-(1-h)*e ≤
    h*∑ i : Fin (m-1), A (waveLowerBlockIndex m i)
  linarith [hJupper j]

private theorem waveMesh_tendsto_zero :
    Tendsto (fun m : ℕ => 1/(m : ℝ)) atTop (𝓝 0) := by
  simpa only [one_div,Function.comp_def] using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop :
    Tendsto (fun m : ℕ => ((m : ℝ)⁻¹)) atTop (𝓝 0))

private theorem WaveTimeModulus.tendsto_mesh_zero {w : ℝ → ℝ} (hw : WaveTimeModulus w) :
    Tendsto (fun m : ℕ => w (1/(m : ℝ))) atTop (𝓝 0) := by
  apply tendsto_order.2
  refine ⟨?_,fun ε hε => hw.mesh_eventually_lt hε⟩
  intro a ha
  exact (eventually_gt_atTop (0 : ℕ)).mono fun _ hm =>
    ha.trans_le (hw.nonneg _ (waveMesh_mem_closed hm))

/-- The fixed-potential lower bound of the deterministic note.
The real liminf has its lower boundedness and upper coboundedness
certificates on the radius tail. -/
theorem deterministicWaveEndpoint_phi_le_liminf {B : ℝ} (hB : 0 < B)
    {w : ℝ → ℝ} (hw : WaveTimeModulus w) {V : UnitTime → ℝ → ℝ}
    (hV : WavePotentialHypA B w V) :
    let f := fun R : ℝ => (1/R)*Real.log
      (deterministicWaveEndpoint R V (⟨1,by simp⟩ : UnitTime) 0)
    IsBoundedUnder (· ≥ ·) atTop f ∧ IsCoboundedUnder (· ≥ ·) atTop f ∧
      spatialPhi V ≤ liminf f atTop := by
  dsimp only
  have hlo := waveLogRate_eventually_nonneg hV
  have hhi := (deterministicWaveEndpoint_limsup_le_phi hB hw hV).1
  refine ⟨isBoundedUnder_of_eventually_ge hlo,hhi.isCoboundedUnder_ge,?_⟩
  have h1 := waveMesh_tendsto_zero.mul_const (Real.sqrt B)
  have h2 : Tendsto (fun m : ℕ => Real.sqrt (2*w (1/(m : ℝ)))) atTop (𝓝 0) := by
    have hh := Real.continuous_sqrt.continuousAt.tendsto.comp ((hw.tendsto_mesh_zero).const_mul 2)
    simpa only [Function.comp_def,mul_zero,Real.sqrt_zero] using hh
  have h3 := ((tendsto_const_nhds (x := (1 : ℝ))).sub waveMesh_tendsto_zero).mul h2
  have he : Tendsto (fun m : ℕ => spatialPhi V-(1/(m : ℝ))*Real.sqrt B-
      (1-1/(m : ℝ))*Real.sqrt (2*w (1/(m : ℝ)))) atTop (𝓝 (spatialPhi V)) := by
    simpa only [zero_mul,sub_zero,mul_zero] using
      (((tendsto_const_nhds (x := spatialPhi V)).sub h1).sub h3)
  apply le_of_tendsto he
  exact (eventually_ge_atTop (2 : ℕ)).mono fun _ hm =>
    (phi_sub_mesh_errors_le_waveLowerBlockSpectralMean hm hw hV).trans
      (waveEndpoint_liminf_ge_spectralMean hB hm hw hV)

/-- Theorem 4.7 of the colored-noise paper, with C∞ spatial sections
as required by its Hypothesis A. -/
theorem deterministicWaveGrowth : DeterministicWaveGrowth := by
  intro V hV
  obtain ⟨B,hB,hBnd⟩ := hV.bounded
  obtain ⟨w,hm,hn,h0,ht,hd⟩ := hV.modulus
  have hw : WaveTimeModulus w := ⟨hm,hn,h0,ht⟩
  have h : WavePotentialHypA B w V :=
    ⟨hV.measurable,hV.nonneg,hBnd,fun t => (hV.smoothSpace t).of_le (by simp),hd⟩
  obtain ⟨hu,_,hSup⟩ := deterministicWaveEndpoint_limsup_le_phi hB hw h
  obtain ⟨hl,_,hInf⟩ := deterministicWaveEndpoint_phi_le_liminf hB hw h
  have ht := tendsto_of_le_liminf_of_limsup_le hInf hSup hu hl
  simpa only [one_div,div_eq_mul_inv,one_mul,mul_one,mul_comm] using ht

/-- Theorem 1.1(i) of the deterministic note, with C¹ spatial sections. -/
theorem deterministicWaveEndpoint_tendsto_phi {B : ℝ} (hB : 0 < B)
    {w : ℝ → ℝ} (hw : WaveTimeModulus w) {V : UnitTime → ℝ → ℝ}
    (hV : WavePotentialHypA B w V) :
    Tendsto (fun R : ℝ => (1/R)*Real.log
      (deterministicWaveEndpoint R V (⟨1,by simp⟩ : UnitTime) 0))
      atTop (𝓝 (spatialPhi V)) := by
  obtain ⟨hu,_,hSup⟩ := deterministicWaveEndpoint_limsup_le_phi hB hw hV
  obtain ⟨hl,_,hInf⟩ := deterministicWaveEndpoint_phi_le_liminf hB hw hV
  exact tendsto_of_le_liminf_of_limsup_le hInf hSup hu hl

end SWEColored
