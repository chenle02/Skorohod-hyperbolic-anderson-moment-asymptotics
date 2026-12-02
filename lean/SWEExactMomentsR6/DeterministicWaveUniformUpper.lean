module

public import SWEExactMomentsR6.DeterministicWaveEnergyChain
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-!
Unqualified numbered references are to the deterministic wave note, arXiv:2611.38873v1.
-/

@[expose] public section
set_option autoImplicit false

open MeasureTheory Set Filter SWER6Amplitude
open scoped Topology BigOperators

namespace SWEColored

/-- The time modulus in the deterministic wave note's Hypothesis A(c).
Only its restriction to the closed unit interval is used. -/
structure WaveTimeModulus (w : ℝ → ℝ) : Prop where
  monotone : MonotoneOn w (Icc 0 1)
  nonneg : ∀ h ∈ Icc (0 : ℝ) 1, 0 ≤ w h
  zero : w 0 = 0
  tendsto_zero : Tendsto w (𝓝[>] (0 : ℝ)) (𝓝 0)

/-- The potential assumptions of Hypothesis A for fixed bound and
modulus, with exactly C¹ spatial sections. -/
structure WavePotentialHypA (B : ℝ) (w : ℝ → ℝ) (V : UnitTime → ℝ → ℝ) : Prop where
  measurable : Measurable (fun q : UnitTime × ℝ => V q.1 q.2)
  nonneg : ∀ t x, 0 ≤ V t x
  bounded : ∀ t x, V t x ≤ B
  contDiffSpace : ∀ t, ContDiff ℝ 1 (V t)
  modulus : ∀ t s x, |V t x-V s x| ≤ w |t.val-s.val|

private theorem WavePotentialHypA.abs_le {B : ℝ} {w : ℝ → ℝ} {V : UnitTime → ℝ → ℝ}
    (h : WavePotentialHypA B w V) (t : UnitTime) (x : ℝ) : |V t x| ≤ B := by
  rw [abs_of_nonneg (h.nonneg t x)]
  exact h.bounded t x

/-- The rate integrand defining Φ in (1.5) is integrable under the
deterministic note's Hypothesis A. -/
theorem WavePotentialHypA.phi_integrable {B : ℝ} {w : ℝ → ℝ} {V : UnitTime → ℝ → ℝ}
    (hw : WaveTimeModulus w) (h : WavePotentialHypA B w V) :
    Integrable (fun t => Real.sqrt (spatialLambda (V t)))
      ((volume : Measure ℝ).comap Subtype.val) := by
  refine spatialPhi_integrable V B (fun t => (h.contDiffSpace t).continuous.measurable)
    h.abs_le ?_
  intro t₀ ε hε
  have he : ∀ᶠ y in 𝓝[>] (0 : ℝ), w y < ε := hw.tendsto_zero.eventually (gt_mem_nhds hε)
  rw [eventually_nhdsWithin_iff] at he
  obtain ⟨δ,hδ,hclose⟩ := Metric.eventually_nhds_iff.1 he
  refine ⟨δ,hδ,fun t ht x => (h.modulus t t₀ x).trans ?_⟩
  have ht' : |t.val-t₀.val| < δ := by
    change dist t.val t₀.val < δ at ht
    rwa [Real.dist_eq] at ht
  rcases eq_or_lt_of_le (abs_nonneg (t.val-t₀.val)) with he0 | hep
  · rw [← he0,hw.zero]
    exact hε.le
  · exact (hclose (by simpa only [Real.dist_eq,sub_zero,abs_abs] using ht') hep).le

private theorem sqrt_le_add_sqrt {a b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a ≤ b+c) : Real.sqrt a ≤ Real.sqrt b+Real.sqrt c := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  nlinarith [Real.sq_sqrt hb,Real.sq_sqrt hc,
    mul_nonneg (Real.sqrt_nonneg b) (Real.sqrt_nonneg c)]

private theorem waveUniformMesh_mem_unit {m : ℕ} (hm : 0 < m) : (1/(m : ℝ)) ∈ Icc 0 1 := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  exact ⟨by positivity,(div_le_one₀ hm').mpr (by exact_mod_cast hm)⟩

private theorem waveBlock_spectral_sqrt_le {m : ℕ} (hm : 0 < m) {B η : ℝ}
    (hη : 0 ≤ η) {w : ℝ → ℝ} (hw : WaveTimeModulus w)
    {V : UnitTime → ℝ → ℝ} (h : WavePotentialHypA B w V)
    (i : Fin m) (t : UnitTime)
    (ht : t.val ∈ Icc (waveBlockStart m i).val (((i.val+1 : ℕ) : ℝ)/(m : ℝ))) :
    Real.sqrt (spatialLambda (frozenWaveBlock m w V i)+η) ≤
      Real.sqrt (spatialLambda (V t))+Real.sqrt (2*w (1/(m : ℝ))+η) := by
  let W := frozenWaveBlock m w V i
  let d := w (1/(m : ℝ))
  have hd : 0 ≤ d := hw.nonneg _ (waveUniformMesh_mem_unit hm)
  have hW := (frozenWaveBlock_contDiff_one w h.contDiffSpace i).continuous.measurable
  have hV := (h.contDiffSpace t).continuous.measurable
  have hWB (x : ℝ) : |W x| ≤ B+d := by
    change |V (waveBlockStart m i) x+d| ≤ _
    rw [abs_of_nonneg (add_nonneg (h.nonneg _ _) hd)]
    linarith [h.bounded (waveBlockStart m i) x]
  have hgap := spatialLambda_lipschitz W (V t) (B+d) B (2*d) hW hV hWB (h.abs_le t)
    (fun x => (frozenWaveBlock_compare hm hw.monotone h.modulus i t x ht).2)
  have hV0 := spatialLambda_nonneg (V t) B hV (h.abs_le t) (h.nonneg t)
  exact sqrt_le_add_sqrt hV0 (by positivity) (by linarith [(abs_le.mp hgap).2])

private theorem wavePartition_integral {m : ℕ} (hm : 0 < m) {F : ℝ → ℝ}
    (hF : IntegrableOn F (Icc (0 : ℝ) 1)) :
    (∑ i : Fin m, ∫ t in ((i.val : ℝ)/(m : ℝ))..(((i.val+1 : ℕ) : ℝ)/(m : ℝ)), F t) =
      ∫ t in (0 : ℝ)..1, F t := by
  let a (k : ℕ) : ℝ := (k : ℝ)/(m : ℝ)
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hi (k : ℕ) (hk : k < m) : IntervalIntegrable F volume (a k) (a (k+1)) := by
    have hle : a k ≤ a (k+1) := by
      dsimp [a]
      gcongr
      omega
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
    refine hF.mono_set fun t ht => ⟨(div_nonneg (Nat.cast_nonneg _) hm'.le).trans ht.1.le, ?_⟩
    apply ht.2.trans
    exact (div_le_one₀ hm').2 (by exact_mod_cast Nat.succ_le_of_lt hk)
  change (∑ i : Fin m, ∫ t in (a i.val)..(a (i.val+1)), F t) = _
  rw [Fin.sum_univ_eq_sum_range (fun k => ∫ t in (a k)..(a (k+1)), F t),
    intervalIntegral.sum_integral_adjacent_intervals hi]
  simp [a,ne_of_gt hm']

/-- The mean of the frozen spectral square roots exceeds Φ by at
most the uniform error from the mesh and η. -/
theorem frozenWaveBlock_spectralMean_le_phi {m : ℕ} (hm : 0 < m) {B η : ℝ}
    (hη : 0 ≤ η) {w : ℝ → ℝ} (hw : WaveTimeModulus w)
    {V : UnitTime → ℝ → ℝ} (h : WavePotentialHypA B w V) :
    (1/(m : ℝ))*(∑ i : Fin m, Real.sqrt (spatialLambda (frozenWaveBlock m w V i)+η)) ≤
      spatialPhi V+Real.sqrt (2*w (1/(m : ℝ))+η) := by
  let f (t : UnitTime) := Real.sqrt (spatialLambda (V t))
  let F := fun t : ℝ => extendUnitPotential (fun s (_ : ℝ) => f s) (t,0)
  let d := Real.sqrt (2*w (1/(m : ℝ))+η)
  let a (k : ℕ) : ℝ := (k : ℝ)/(m : ℝ)
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hfi : Integrable f ((volume : Measure ℝ).comap Subtype.val) := h.phi_integrable hw
  have hFe (t : UnitTime) : F t.val = f t := by
    simp only [F, extendUnitPotential, dite_eq_left t.property]
  have hFi : IntegrableOn F (Icc 0 1) := by
    unfold IntegrableOn
    rw [← map_comap_subtype_coe measurableSet_Icc]
    exact (MeasurableEmbedding.subtype_coe measurableSet_Icc).integrable_map_iff.mpr
      (by simpa only [Function.comp_def,hFe] using hfi)
  have hΦ : (∫ t in (0 : ℝ)..1, F t) = spatialPhi V := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
      ← integral_subtype_comap measurableSet_Icc]
    exact integral_congr_ae (Eventually.of_forall hFe)
  have hblock (i : Fin m) :
      (1/(m : ℝ))*Real.sqrt (spatialLambda (frozenWaveBlock m w V i)+η) ≤
        (∫ t in (a i.val)..(a (i.val+1)), F t)+d*(1/(m : ℝ)) := by
    have ha : 0 ≤ a i.val := div_nonneg (Nat.cast_nonneg _) hm'.le
    have hb : a (i.val+1) ≤ 1 := (div_le_one₀ hm').2
      (by exact_mod_cast Nat.succ_le_of_lt i.isLt)
    have hwidth : a (i.val+1)-a i.val=1/(m : ℝ) := by
      simp only [a,Nat.cast_add,Nat.cast_one,add_div,add_sub_cancel_left]
    have hab : a i.val ≤ a (i.val+1) := by
      apply sub_nonneg.mp
      rw [hwidth]
      positivity
    have hi : IntervalIntegrable F volume (a i.val) (a (i.val+1)) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
      exact hFi.mono_set fun t ht => ⟨ha.trans ht.1.le,ht.2.trans hb⟩
    have he : ∀ t ∈ Icc (a i.val) (a (i.val+1)),
        Real.sqrt (spatialLambda (frozenWaveBlock m w V i)+η) ≤ F t+d := by
      intro t ht
      let τ : UnitTime := ⟨t,ha.trans ht.1,ht.2.trans hb⟩
      rw [show t=τ.val from rfl,hFe]
      exact waveBlock_spectral_sqrt_le hm hη hw h i τ ht
    have hmono := intervalIntegral.integral_mono_on hab intervalIntegrable_const
      (hi.add intervalIntegrable_const) he
    rw [intervalIntegral.integral_const,intervalIntegral.integral_add hi intervalIntegrable_const,
      intervalIntegral.integral_const,hwidth,smul_eq_mul,smul_eq_mul] at hmono
    linarith
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m))) fun i _ => hblock i
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, wavePartition_integral hm hFi,hΦ] at hs
  have he : (m : ℝ)*(d*(1/(m : ℝ))) = d := by field_simp
  rwa [he] at hs

/-- With fixed mesh and η, the energy argument gives a polynomial
prefactor with one constant for all admissible potentials and radii. -/
theorem deterministicWaveEndpoint_uniformEnergyBound {m : ℕ} (hm : 0 < m) {B η : ℝ}
    (hB : 0 ≤ B) (hη : 0 < η) {w : ℝ → ℝ} (hw : WaveTimeModulus w) :
    ∃ C > (0 : ℝ), ∀ (V : UnitTime → ℝ → ℝ), WavePotentialHypA B w V →
      ∀ R > (0 : ℝ),
      let v := deterministicWaveEndpoint R V (⟨1,by simp⟩ : UnitTime) 0
      1 ≤ v ∧ v ≤ C*Real.sqrt (1+R)*
        Real.exp (R*(1/(m : ℝ))*
          ∑ i : Fin m, Real.sqrt (spatialLambda (frozenWaveBlock m w V i)+η)) := by
  let d := w (1/(m : ℝ))
  let K := ∫ x, (deriv (waveCutoffBump : ℝ → ℝ) x)^2
  let M := ∫ x : ℝ, (waveCutoffBump x)^2
  let C₀ := K+(2*B+2*d+η)*M
  let J := (1+3*d/η)^(m-1)
  let P := 2*Real.sqrt (η+B+d)/η
  let C := P*(C₀*J)
  have hd : 0 ≤ d := hw.nonneg _ (waveUniformMesh_mem_unit hm)
  have hK : 0 ≤ K := integral_nonneg fun x => sq_nonneg _
  have hM : 0 ≤ M := integral_nonneg fun x => sq_nonneg _
  have hj : 0 ≤ J := by dsimp [J]; positivity
  have hp : 0 ≤ P := by dsimp [P]; positivity
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  have hC : 0 ≤ C := mul_nonneg hp (mul_nonneg hC₀ hj)
  refine ⟨Real.sqrt (1+C),Real.sqrt_pos.2 (by positivity),?_⟩
  intro V h R hR
  dsimp only
  obtain ⟨hu,huB,huEq⟩ := frozenWaveSolution_spec hm hR hB hd h.measurable h.nonneg h.bounded
  obtain ⟨_,hle,hdom⟩ := frozenWaveFixedPoint_endpoint_compare hm hR hB
    (Real.cosh_pos _).le hw.monotone hd h.measurable h.nonneg h.bounded h.modulus hu huB huEq
  refine ⟨hle,?_⟩
  let v := deterministicWaveEndpoint R V (⟨1,by simp⟩ : UnitTime) 0
  let S := R*(1/(m : ℝ))*∑ i : Fin m, Real.sqrt (spatialLambda (frozenWaveBlock m w V i)+η)
  have hv : 0 ≤ v := zero_le_one.trans hle
  have ht := (frozenWaveSolution_pointTrace_energy hm hR hB hη hd h.measurable
    h.nonneg h.bounded h.contDiffSpace ⟨m-1,by omega⟩).2.2
  have he := frozenWaveSlabEnergy_at_one hm hR hB hη hd h.measurable
    h.nonneg h.bounded h.contDiffSpace h.modulus
  have hi := frozenWaveSlabEnergy_initial_le (η := η) hm hR hB hd h.measurable
    h.nonneg h.bounded h.contDiffSpace ⟨0,hm⟩
  dsimp only at ht he hi
  have hs :
      v^2 ≤ C*(1+R)*Real.exp (2*R*(1/(m : ℝ))*
          ∑ i : Fin m, Real.sqrt (spatialLambda (frozenWaveBlock m w V i)+η)) := by
    have hvv := pow_le_pow_left₀ hv (hdom.trans (le_abs_self _)) 2
    refine hvv.trans (ht.trans ?_)
    have hh := he.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hi.1.trans hi.2) hj) (Real.exp_pos _).le)
    refine (mul_le_mul_of_nonneg_left hh hp).trans_eq ?_
    dsimp [C,C₀,P,J,K,M,d]
    ring
  have hExp : Real.exp (2*R*(1/(m : ℝ))*
          ∑ i : Fin m, Real.sqrt (spatialLambda (frozenWaveBlock m w V i)+η)) =
      Real.exp S^2 := by
    rw [pow_two,← Real.exp_add]
    congr 1
    dsimp [S]
    ring
  rw [hExp] at hs
  calc
    v = Real.sqrt (v^2) := (Real.sqrt_sq hv).symm
    _ ≤ Real.sqrt ((1+C)*(1+R)*Real.exp S^2) := by
      apply Real.sqrt_le_sqrt
      exact hs.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (sq_nonneg _))
    _ = Real.sqrt (1+C)*Real.sqrt (1+R)*Real.exp S := by
      rw [Real.sqrt_mul (by positivity : 0 ≤ (1+C)*(1+R)),Real.sqrt_mul (by positivity : 0 ≤ 1+C),
        Real.sqrt_sq (Real.exp_pos _).le]

private theorem tendsto_log_wavePrefactor (C : ℝ) (hC : 0 < C) :
    Tendsto (fun R : ℝ => Real.log (C*Real.sqrt (1+R))/R) atTop (𝓝 0) := by
  have hshift : Tendsto (fun R : ℝ => R+1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_id
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp hshift
  have hlog : Tendsto (fun R : ℝ => Real.log (1+R)/R) atTop (𝓝 0) := by
    simpa only [Function.comp_def,pow_one,one_mul,add_neg_cancel_right,add_comm (1 : ℝ)] using h
  have hc : Tendsto (fun R : ℝ => Real.log C/R) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using
      (tendsto_const_nhds (x := Real.log C)).mul tendsto_inv_atTop_zero
  have ha := hc.add (hlog.div_const 2)
  simp only [zero_div,add_zero] at ha
  apply ha.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  rw [Real.log_mul hC.ne' (Real.sqrt_pos.2 (by positivity : 0 < 1+R)).ne',
    Real.log_sqrt (by positivity)]
  ring

private theorem WaveTimeModulus.eventually_mesh_small {w : ℝ → ℝ}
    (hw : WaveTimeModulus w) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, w (1/(m : ℝ)) < ε := by
  have ht : Tendsto (fun m : ℕ => 1/(m : ℝ)) atTop (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_,?_⟩
    · simpa only [one_div,Function.comp_def] using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop :
        Tendsto (fun m : ℕ => ((m : ℝ)⁻¹)) atTop (𝓝 0))
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
      exact one_div_pos.mpr (by exact_mod_cast hm)
  exact (hw.tendsto_zero.comp ht).eventually (gt_mem_nhds hε)

/-- Theorem 1.1(ii) of the deterministic note. The radius threshold
depends on the bound, modulus and error, and is uniform in the potential. -/
theorem deterministicWaveEndpoint_uniformUpper {B : ℝ} (hB : 0 < B)
    {w : ℝ → ℝ} (hw : WaveTimeModulus w) {ε : ℝ} (hε : 0 < ε) :
    ∃ R₀ > (0 : ℝ), ∀ (V : UnitTime → ℝ → ℝ), WavePotentialHypA B w V →
      ∀ R ≥ R₀,
        (1/R)*Real.log (deterministicWaveEndpoint R V (⟨1,by simp⟩ : UnitTime) 0) ≤
          spatialPhi V+ε := by
  let η := ε^2/8
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨m,hm,hmSmall⟩ :=
    ((eventually_gt_atTop (0 : ℕ)).and
      (hw.eventually_mesh_small (show 0 < ε^2/16 by positivity))).exists
  have herror : Real.sqrt (2*w (1/(m : ℝ))+η) ≤ ε/2 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    dsimp [η]
    nlinarith [hmSmall]
  obtain ⟨C,hC,hEnergy⟩ := deterministicWaveEndpoint_uniformEnergyBound hm hB.le hη hw
  obtain ⟨T,hT⟩ := eventually_atTop.mp
    ((tendsto_log_wavePrefactor C hC).eventually (gt_mem_nhds (show 0 < ε/2 by positivity)))
  refine ⟨max 1 T, (zero_lt_one.trans_le (le_max_left _ _)), ?_⟩
  intro V hV R hR0
  have hR : 0 < R := zero_lt_one.trans_le ((le_max_left 1 T).trans hR0)
  obtain ⟨hOne,hUpper⟩ := hEnergy V hV R hR
  let v := deterministicWaveEndpoint R V (⟨1,by simp⟩ : UnitTime) 0
  let S := (1/(m : ℝ))*(∑ i : Fin m, Real.sqrt (spatialLambda (frozenWaveBlock m w V i)+η))
  have hv : 0 < v := zero_lt_one.trans_le hOne
  have hlog := Real.log_le_log hv hUpper
  have harg : 0 < C*Real.sqrt (1+R) := by positivity
  rw [Real.log_mul harg.ne' (Real.exp_pos _).ne',Real.log_exp] at hlog
  have hrate : (1/R)*Real.log v ≤ S+Real.log (C*Real.sqrt (1+R))/R := by
    have hh := div_le_div_of_nonneg_right hlog hR.le
    have he : (Real.log (C*Real.sqrt (1+R))+R*(1/(m : ℝ))*
        (∑ i : Fin m, Real.sqrt (spatialLambda (frozenWaveBlock m w V i)+η)))/R =
          S+Real.log (C*Real.sqrt (1+R))/R := by
      dsimp [S]
      field_simp
      ring
    rw [he] at hh
    simpa only [one_div,div_eq_mul_inv,one_mul,mul_comm (R⁻¹)] using hh
  have hs := frozenWaveBlock_spectralMean_le_phi hm hη.le hw hV
  have hlast := hT R ((le_max_right 1 T).trans hR0)
  exact hrate.trans (by linarith [show S ≤ spatialPhi V+Real.sqrt (2*w (1/(m : ℝ))+η) from hs])

/-- Corollary 3.5 of the deterministic note, with the upper boundedness
and lower coboundedness of the logarithmic rate on the radius tail. -/
theorem deterministicWaveEndpoint_limsup_le_phi {B : ℝ} (hB : 0 < B)
    {w : ℝ → ℝ} (hw : WaveTimeModulus w) {V : UnitTime → ℝ → ℝ}
    (hV : WavePotentialHypA B w V) :
    let f := fun R : ℝ =>
      (1/R)*Real.log (deterministicWaveEndpoint R V (⟨1,by simp⟩ : UnitTime) 0)
    IsBoundedUnder (· ≤ ·) atTop f ∧ IsCoboundedUnder (· ≤ ·) atTop f ∧
      limsup f atTop ≤ spatialPhi V := by
  dsimp only
  let f (R : ℝ) := (1/R)*Real.log (deterministicWaveEndpoint R V (⟨1,by simp⟩ : UnitTime) 0)
  have hlo : ∀ᶠ R : ℝ in atTop, 0 ≤ f R := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact mul_nonneg (by positivity)
      (Real.log_nonneg (deterministicWaveEndpoint_one_le hR V ⟨1,by simp⟩ 0 hV.nonneg))
  have hhi (ε : ℝ) (hε : 0 < ε) : ∀ᶠ R : ℝ in atTop, f R ≤ spatialPhi V+ε := by
    obtain ⟨R₀,_,hR₀⟩ := deterministicWaveEndpoint_uniformUpper hB hw hε
    exact (eventually_ge_atTop R₀).mono fun R hR => hR₀ V hV R hR
  have hBdd := isBoundedUnder_of_eventually_le (hhi 1 one_pos)
  have hCobdd := isCoboundedUnder_le_of_eventually_le atTop hlo
  exact ⟨hBdd,hCobdd,le_of_forall_pos_le_add fun ε hε => limsup_le_of_le hCobdd (hhi ε hε)⟩

/-- The fixed-potential upper bound for the existing companion
hypothesis, using only its implied first-order spatial regularity. -/
theorem PotentialHypA.deterministicWave_limsup_le {V : UnitTime → ℝ → ℝ}
    (h : PotentialHypA V) :
    limsup (fun R : ℝ => (1/R)*Real.log
      (deterministicWaveEndpoint R V (⟨1,by simp⟩ : UnitTime) 0)) atTop ≤ spatialPhi V := by
  obtain ⟨B,hB,hBound⟩ := h.bounded
  obtain ⟨w,hm,hn,hz,ht,hd⟩ := h.modulus
  exact (deterministicWaveEndpoint_limsup_le_phi hB (w := w) ⟨hm,hn,hz,ht⟩
    ⟨h.measurable,h.nonneg,hBound,fun t => (h.smoothSpace t).of_le (by simp),hd⟩).2.2

/-- Split a bound by a sum into the sum of square roots. -/
theorem sqrt_le_add_sqrt_of_le_add {a b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a ≤ b+c) : Real.sqrt a ≤ Real.sqrt b+Real.sqrt c :=
  sqrt_le_add_sqrt hb hc h

/-- Sum the integrals over the uniform time partition. -/
theorem integral_wavePartition {m : ℕ} (hm : 0 < m) {F : ℝ → ℝ}
    (hF : IntegrableOn F (Icc (0 : ℝ) 1)) :
    (∑ i : Fin m, ∫ t in ((i.val : ℝ)/(m : ℝ))..(((i.val+1 : ℕ) : ℝ)/(m : ℝ)), F t) =
      ∫ t in (0 : ℝ)..1, F t :=
  wavePartition_integral hm hF

/-- The value of the time modulus at the mesh is eventually smaller
than any positive tolerance. -/
theorem WaveTimeModulus.mesh_eventually_lt {w : ℝ → ℝ}
    (hw : WaveTimeModulus w) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, w (1/(m : ℝ)) < ε :=
  hw.eventually_mesh_small hε

end SWEColored
