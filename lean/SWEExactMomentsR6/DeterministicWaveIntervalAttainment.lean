module

public import SWEExactMomentsR6.DeterministicWaveIntervalRayleigh
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Tactic

/-!
Unqualified numbered references are to the deterministic wave note, arXiv:2611.38873v1.
-/

@[expose] public section
set_option autoImplicit false

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace SWEColored

/-- Sums in the primitive representation of the interval space. -/
noncomputable def WaveDirichletSection.add {L : ℝ} (g k : WaveDirichletSection L) :
    WaveDirichletSection L where
  gradient := g.gradient+k.gradient
  integral_zero := by
    rw [integral_congr_ae (Lp.coeFn_add g.gradient k.gradient)]
    simp only [Pi.add_apply,integral_add g.gradient_integrable k.gradient_integrable,
      g.integral_zero,k.integral_zero,zero_add]

theorem WaveDirichletSection.value_add {L : ℝ} (g k : WaveDirichletSection L) (x : ℝ) :
    (g.add k).value x = g.value x+k.value x := by
  unfold WaveDirichletSection.value WaveDirichletSection.add
  rw [integral_congr_ae (ae_restrict_of_ae (s := Iic x) (Lp.coeFn_add g.gradient k.gradient))]
  simp only [Pi.add_apply,integral_add g.gradient_integrable.restrict k.gradient_integrable.restrict]

/-- Differences in the primitive representation of the interval space. -/
noncomputable def WaveDirichletSection.sub {L : ℝ} (g k : WaveDirichletSection L) :
    WaveDirichletSection L :=
  g.add (k.smul (-1))

theorem WaveDirichletSection.gradient_sub {L : ℝ} (g k : WaveDirichletSection L) :
    (g.sub k).gradient = g.gradient-k.gradient := by
  change g.gradient+(-1 : ℝ) • k.gradient = _
  rw [neg_one_smul,sub_eq_add_neg]

theorem WaveDirichletSection.value_sub {L : ℝ} (g k : WaveDirichletSection L) (x : ℝ) :
    (g.sub k).value x = g.value x-k.value x := by
  unfold WaveDirichletSection.sub
  rw [WaveDirichletSection.value_add,WaveDirichletSection.value_smul]
  ring

private theorem interval_potential_parallelogram {L B : ℝ} {W : ℝ → ℝ} (hm : Measurable W)
    (hW : ∀ x, |W x| ≤ B) (g k : WaveDirichletSection L) :
    (∫ x, W x*((g.value x-k.value x)/2)^2 ∂waveIntervalMeasure L) +
      (∫ x, W x*((g.value x+k.value x)/2)^2 ∂waveIntervalMeasure L) =
      ((∫ x, W x*(g.value x)^2 ∂waveIntervalMeasure L) +
       ∫ x, W x*(k.value x)^2 ∂waveIntervalMeasure L)/2 := by
  have i1 := (waveIntervalRayleighForm_integrable hm hW ((g.add k).smul (1/2))).1
  have i2 := (waveIntervalRayleighForm_integrable hm hW ((g.sub k).smul (1/2))).1
  have v1 (x : ℝ) : ((g.add k).smul (1/2)).value x = (g.value x+k.value x)/2 := by
    rw [WaveDirichletSection.value_smul,WaveDirichletSection.value_add]
    ring
  have v2 (x : ℝ) : ((g.sub k).smul (1/2)).value x = (g.value x-k.value x)/2 := by
    rw [WaveDirichletSection.value_smul,WaveDirichletSection.value_sub]
    ring
  simp only [v1] at i1
  simp only [v2] at i2
  rw [← integral_add i2 i1,← integral_add (waveIntervalRayleighForm_integrable hm hW g).1
    (waveIntervalRayleighForm_integrable hm hW k).1,← integral_div]
  congr 1
  funext x
  ring

/-- The midpoint Rayleigh bound controls the derivative half-difference
without any assumption on the sign of the interval spectral value. -/
theorem waveIntervalGradient_midpoint_le {L B : ℝ} {W : ℝ → ℝ} (hm : Measurable W)
    (hW : ∀ x, |W x| ≤ B) (g k : WaveDirichletSection L) :
    ‖(1/2 : ℝ) • (g.gradient-k.gradient)‖^2 ≤
      (∫ x, W x*((g.value x-k.value x)/2)^2 ∂waveIntervalMeasure L) +
      waveIntervalLambda L W *
        (∫ x, ((g.value x+k.value x)/2)^2 ∂waveIntervalMeasure L) -
      (waveIntervalRayleighForm W g+waveIntervalRayleighForm W k)/2 := by
  let u := (g.add k).smul (1/2)
  have hu (x : ℝ) : u.value x = (g.value x+k.value x)/2 := by
    dsimp [u]
    rw [WaveDirichletSection.value_smul,WaveDirichletSection.value_add]
    ring
  have hg : u.gradient = (1/2 : ℝ) • (g.gradient+k.gradient) := rfl
  have hj := waveIntervalRayleighForm_le_lambda_mul_sq hm hW u
  have hp := parallelogram_law_with_norm ℝ g.gradient k.gradient
  have hpot := interval_potential_parallelogram hm hW g k
  unfold waveIntervalRayleighForm at hj ⊢
  rw [← waveIntervalGradient_norm_sq,hg] at hj
  simp only [hu] at hj
  rw [← waveIntervalGradient_norm_sq,← waveIntervalGradient_norm_sq]
  rw [norm_smul,mul_pow] at *
  norm_num at *
  nlinarith

private theorem interval_potential_le {L B : ℝ} {W : ℝ → ℝ} (hm : Measurable W)
    (hW : ∀ x, |W x| ≤ B) (g : WaveDirichletSection L) :
    (∫ x, W x*(g.value x)^2 ∂waveIntervalMeasure L) ≤
      B*(∫ x, (g.value x)^2 ∂waveIntervalMeasure L) := by
  rw [← integral_const_mul]
  apply integral_mono (waveIntervalRayleighForm_integrable hm hW g).1
    (g.value_memLp.integrable_sq.restrict.const_mul B)
  intro x
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hW x)) (sq_nonneg _)

private theorem interval_normalized_gradient_difference_le {L B : ℝ} {W : ℝ → ℝ}
    (hm : Measurable W) (hW : ∀ x, |W x| ≤ B) (g k : WaveDirichletTest L) :
    ‖g.val.gradient-k.val.gradient‖^2 ≤
      (B+|waveIntervalLambda L W|)*
        (∫ x, (g.val.value x-k.val.value x)^2 ∂waveIntervalMeasure L) +
      4*(waveIntervalLambda L W-(waveIntervalRayleighForm W g.val+
        waveIntervalRayleighForm W k.val)/2) := by
  let u := g.val.sub k.val
  let D := ∫ x, (u.value x)^2 ∂waveIntervalMeasure L
  have hd (x : ℝ) : u.value x = g.val.value x-k.val.value x :=
    WaveDirichletSection.value_sub g.val k.val x
  have hD : 0 ≤ D := integral_nonneg fun x => sq_nonneg _
  have hD4 : (∫ x, ((g.val.value x-k.val.value x)/2)^2 ∂waveIntervalMeasure L) = D/4 := by
    rw [← integral_div]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      change ((g.val.value x-k.val.value x)/2)^2 = (u.value x)^2/4
      rw [hd]
      ring
  have hW4 : (∫ x, W x*((g.val.value x-k.val.value x)/2)^2 ∂waveIntervalMeasure L) ≤ B*(D/4) := by
    have he : (∫ x, W x*((g.val.value x-k.val.value x)/2)^2 ∂waveIntervalMeasure L) =
        (∫ x, W x*(u.value x)^2 ∂waveIntervalMeasure L)/4 := by
      rw [← integral_div]
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        change W x*((g.val.value x-k.val.value x)/2)^2 = W x*(u.value x)^2/4
        rw [hd]
        ring
    rw [he,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (interval_potential_le hm hW u) (by norm_num)
  have hMass := interval_potential_parallelogram (W := fun _ => 1) (B := 1)
    measurable_const (by simp) g.val k.val
  simp only [one_mul,g.property,k.property,hD4] at hMass
  have hMid : (∫ x, ((g.val.value x+k.val.value x)/2)^2 ∂waveIntervalMeasure L) = 1-D/4 := by
    linarith
  have h := waveIntervalGradient_midpoint_le hm hW g.val k.val
  rw [hMid,norm_smul,mul_pow] at h
  norm_num at h
  have hL := mul_le_mul_of_nonneg_right (neg_le_abs (waveIntervalLambda L W)) hD
  have hD_eq : D = ∫ x, (g.val.value x-k.val.value x)^2 ∂waveIntervalMeasure L :=
    integral_congr_ae (Eventually.of_forall fun x => congrArg (fun y : ℝ => y^2) (hd x))
  rw [← hD_eq]
  nlinarith [hW4,hL]

private noncomputable def WaveDirichletSection.closedMap {L : ℝ} (g : WaveDirichletSection L) :
    BoundedContinuousFunction (Icc (-L) L) ℝ := by
  haveI : CompactSpace (Icc (-L) L) := isCompact_iff_compactSpace.mp isCompact_Icc
  exact BoundedContinuousFunction.mkOfCompact ⟨fun x => g.value x.val,
    g.continuous_value.comp continuous_subtype_val⟩

private theorem WaveDirichletSection.closedMap_dist_apply_le {L C : ℝ}
    (g : WaveDirichletSection L) (hC : ‖g.gradient‖ ≤ C) (x y : Icc (-L) L) :
    dist (g.closedMap x) (g.closedMap y) ≤ C*Real.sqrt (dist x y) := by
  change |g.value x.val-g.value y.val| ≤ C*Real.sqrt |x.val-y.val|
  rcases le_total y.val x.val with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact (g.value_holder h).trans (mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg _))
  · rw [abs_sub_comm (g.value x.val),abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
    exact (g.value_holder h).trans (mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg _))

private theorem halfHolder_uniformEquicontinuous {ι X : Type} [PseudoMetricSpace X]
    {F : ι → X → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i x y, dist (F i x) (F i y) ≤ C*Real.sqrt (dist x y)) :
    UniformEquicontinuous F := by
  rw [Metric.uniformEquicontinuous_iff]
  intro ε hε
  have hc : Continuous (fun r : ℝ => C*Real.sqrt r) := continuous_const.mul Real.continuous_sqrt
  obtain ⟨δ,hδ,hs⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := 0)) ε hε
  refine ⟨δ,hδ,fun x y hxy i => (h i x y).trans_lt ?_⟩
  have hd : dist (dist x y) (0 : ℝ) < δ := by
    simpa only [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg] using hxy
  have hm := hs hd
  simpa only [Real.sqrt_zero,mul_zero,Real.dist_eq,sub_zero,
    abs_of_nonneg (mul_nonneg hC (Real.sqrt_nonneg (dist x y)))] using hm

private theorem waveDirichlet_exists_uniform_subsequence {L C : ℝ}
    (g : ℕ → WaveDirichletSection L) (hC : 0 ≤ C) (h : ∀ n, ‖(g n).gradient‖ ≤ C) :
    ∃ f : BoundedContinuousFunction (Icc (-L) L) ℝ, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Tendsto (fun n => (g (σ n)).closedMap) atTop (𝓝 f) := by
  let F (n : ℕ) := (g n).closedMap
  let A := Set.range F
  let M := C*Real.sqrt (2*L)
  have hM : ∀ (f : BoundedContinuousFunction (Icc (-L) L) ℝ) (x : Icc (-L) L), f ∈ A → f x ∈ Icc (-M) M := by
    rintro f x ⟨n,rfl⟩
    apply abs_le.mp
    have hv := (g n).value_holder x.property.1
    rw [(g n).value_eq_zero_left le_rfl,sub_zero] at hv
    have hd : x.val-(-L) ≤ 2*L := by linarith [x.property.2]
    exact hv.trans (mul_le_mul (h n) (Real.sqrt_le_sqrt hd) (Real.sqrt_nonneg _) hC)
  have heq : Equicontinuous ((↑) : A → Icc (-L) L → ℝ) :=
    (halfHolder_uniformEquicontinuous (C := C) hC fun f x y => by
      obtain ⟨n,hn⟩ := f.property
      rw [← hn]
      exact (g n).closedMap_dist_apply_le (h n) x y).equicontinuous
  have hcompact := BoundedContinuousFunction.arzela_ascoli (Icc (-M) M) isCompact_Icc A hM heq
  obtain ⟨f,_,σ,hσ,hlim⟩ := hcompact.tendsto_subseq (x := F) (fun n => subset_closure ⟨n,rfl⟩)
  exact ⟨f,σ,hσ,hlim⟩

private theorem waveInterval_integral_norm_le (L : ℝ) (A : Set ℝ)
    (p : Lp ℝ 2 (waveIntervalMeasure L)) :
    ‖∫ x in A, p x ∂waveIntervalMeasure L‖ ≤
      Real.sqrt ((waveIntervalMeasure L).real univ)*‖p‖ := by
  let μ := waveIntervalMeasure L
  let ν := μ.restrict A
  have hp : MemLp p 2 ν := (Lp.memLp p).restrict _
  have hone : MemLp (fun _ : ℝ => (1 : ℝ)) 2 ν := memLp_const _
  have hcc : Real.HolderConjugate (2 : ℝ) 2 := Real.holderConjugate_iff.mpr (by norm_num)
  have hc := integral_mul_norm_le_Lp_mul_Lq (μ := ν) hcc
    (by simpa using hp) (by simpa using hone)
  simp only [Real.norm_eq_abs,abs_one,mul_one,Real.rpow_two,sq_abs,one_pow,
    ← Real.sqrt_eq_rpow,integral_const,smul_eq_mul] at hc
  have hq : (∫ x, (p x)^2 ∂ν) ≤ ‖p‖^2 := by
    rw [waveIntervalGradient_norm_sq]
    exact setIntegral_le_integral (Lp.memLp p).integrable_sq
      (Eventually.of_forall fun x => sq_nonneg _)
  have hV : ν.real univ ≤ μ.real univ :=
    ENNReal.toReal_mono (measure_ne_top μ univ) (Measure.restrict_le_self _)
  change ‖∫ x, p x ∂ν‖ ≤ _
  calc
    _ ≤ ∫ x, ‖p x‖ ∂ν := norm_integral_le_integral_norm _
    _ ≤ Real.sqrt (∫ x, (p x)^2 ∂ν)*Real.sqrt (ν.real univ) := by simpa only [Real.norm_eq_abs] using hc
    _ ≤ ‖p‖*Real.sqrt (μ.real univ) := by
      apply mul_le_mul
      · rw [← Real.sqrt_sq (norm_nonneg p)]
        exact Real.sqrt_le_sqrt hq
      · exact Real.sqrt_le_sqrt hV
      · exact Real.sqrt_nonneg _
      · exact norm_nonneg _
    _ = _ := mul_comm _ _

private noncomputable def waveIntervalIntegral (L : ℝ) (A : Set ℝ) :
    Lp ℝ 2 (waveIntervalMeasure L) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun p => ∫ x in A, p x ∂waveIntervalMeasure L
      map_add' := by
        intro p q
        change (∫ x in A, (p+q) x ∂waveIntervalMeasure L) = _
        rw [integral_congr_ae (ae_restrict_of_ae (s := A) (Lp.coeFn_add p q))]
        simp only [Pi.add_apply,integral_add
          ((Lp.memLp p).integrable (by norm_num)).restrict
          ((Lp.memLp q).integrable (by norm_num)).restrict]
      map_smul' := by
        intro c p
        change (∫ x in A, (c • p) x ∂waveIntervalMeasure L) = _
        rw [integral_congr_ae (ae_restrict_of_ae (s := A) (Lp.coeFn_smul c p))]
        simp only [Pi.smul_apply,integral_smul,RingHom.id_apply] }
    (Real.sqrt ((waveIntervalMeasure L).real univ)) (waveInterval_integral_norm_le L A)

private theorem waveIntervalIntegral_apply (L : ℝ) (A : Set ℝ)
    (p : Lp ℝ 2 (waveIntervalMeasure L)) :
    waveIntervalIntegral L A p = ∫ x in A, p x ∂waveIntervalMeasure L := rfl

private theorem interval_sq_difference_le {L d : ℝ}
    (g k : WaveDirichletSection L) (h : dist g.closedMap k.closedMap ≤ d) :
    (∫ x, (g.value x-k.value x)^2 ∂waveIntervalMeasure L) ≤
      (waveIntervalMeasure L).real univ*d^2 := by
  let μ := waveIntervalMeasure L
  have hI : Integrable (fun x => (g.value x-k.value x)^2) μ := by
    change Integrable (fun x => (g.value x-k.value x)^2)
      ((volume : Measure ℝ).restrict (Ioo (-L) L))
    have h' := (g.sub k).value_memLp.integrable_sq.restrict (s := Ioo (-L) L)
    simpa only [WaveDirichletSection.value_sub] using h'
  have hc : Integrable (fun _ : ℝ => d^2) μ := integrable_const _
  have hmono := integral_mono_ae hI hc ?_
  · simpa only [integral_const,smul_eq_mul] using hmono
  · filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo (-L) L) measurableSet_Ioo] with x hx
    let y : Icc (-L) L := ⟨x,hx.1.le,hx.2.le⟩
    have hxy := (BoundedContinuousFunction.dist_coe_le_dist y
      (f := g.closedMap) (g := k.closedMap)).trans h
    change |g.value x-k.value x| ≤ d at hxy
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hxy 2

private theorem waveDirichlet_gradient_cauchy {L B : ℝ} {W : ℝ → ℝ} (hm : Measurable W)
    (hW : ∀ x, |W x| ≤ B) (g : ℕ → WaveDirichletTest L)
    (hF : CauchySeq (fun n => (g n).val.closedMap))
    (hJ : Tendsto (fun n => waveIntervalRayleighForm W (g n).val) atTop
      (𝓝 (waveIntervalLambda L W))) :
    CauchySeq (fun n => (g n).val.gradient) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  let lam := waveIntervalLambda L W
  let M := (B+|lam|)*(waveIntervalMeasure L).real univ
  have hB := (abs_nonneg (W 0)).trans (hW 0)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  let δ := min 1 (ε^2/(2*(M+1)))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  have hδM : M*δ^2 ≤ ε^2/2 := by
    have hδ' : δ ≤ ε^2/(2*(M+1)) := min_le_right _ _
    have hA := (le_div_iff₀ (by positivity : 0 < 2*(M+1))).1 hδ'
    have hsq : δ^2 ≤ δ := by nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hδ₁)]
    exact (mul_le_mul_of_nonneg_left hsq hM).trans (by nlinarith)
  obtain ⟨nF,hnF⟩ := Metric.cauchySeq_iff.1 hF δ hδ
  obtain ⟨nJ,hnJ⟩ := eventually_atTop.mp
    (hJ.eventually (Ioi_mem_nhds (show lam-ε^2/8 < lam by nlinarith)))
  refine ⟨max nF nJ,?_⟩
  intro n hn k hk
  have hdist := hnF n ((le_max_left _ _).trans hn) k ((le_max_left _ _).trans hk)
  have hD := interval_sq_difference_le (g n).val (g k).val hdist.le
  have hD' := mul_le_mul_of_nonneg_left hD (add_nonneg hB (abs_nonneg lam))
  have hD'' : (B+|lam|)*
      (∫ x, ((g n).val.value x-(g k).val.value x)^2 ∂waveIntervalMeasure L) ≤ ε^2/2 :=
    hD'.trans (by simpa only [M,mul_assoc] using hδM)
  have hnJ' := hnJ n ((le_max_right _ _).trans hn)
  have hkJ' := hnJ k ((le_max_right _ _).trans hk)
  have hh := interval_normalized_gradient_difference_le hm hW (g n) (g k)
  rw [dist_eq_norm]
  apply (sq_lt_sq₀ (norm_nonneg _) hε.le).1
  linarith

private theorem waveInterval_exists_maximizingSequence {L B : ℝ} (hL : 0 < L)
    {W : ℝ → ℝ} (hm : Measurable W) (hW : ∀ x, |W x| ≤ B) :
    ∃ g : ℕ → WaveDirichletTest L, ∃ C ≥ (0 : ℝ),
      (∀ n, ‖(g n).val.gradient‖ ≤ C) ∧
      Tendsto (fun n => waveIntervalRayleighForm W (g n).val) atTop
        (𝓝 (waveIntervalLambda L W)) := by
  let lam := waveIntervalLambda L W
  let e (n : ℕ) := 1/((n : ℝ)+1)
  have hepos (n : ℕ) : 0 < e n := by dsimp [e]; positivity
  have heBound (n : ℕ) : e n ≤ 1 := by
    dsimp [e]
    exact (div_le_one₀ (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hex (n : ℕ) : ∃ g : WaveDirichletTest L, lam-e n < waveIntervalRayleighForm W g.val := by
    obtain ⟨a,⟨g,rfl⟩,hg⟩ := exists_lt_of_lt_csSup (waveIntervalRayleigh_range_nonempty hL W)
      (show lam-e n < lam from sub_lt_self _ (hepos n))
    exact ⟨g,hg⟩
  choose g hg using hex
  let C := Real.sqrt (max 0 (B-lam+1))
  refine ⟨g,C,Real.sqrt_nonneg _,?_ ,?_⟩
  · intro n
    have hp := interval_potential_le hm hW (g n).val
    rw [(g n).property,mul_one] at hp
    have hn := hg n
    unfold waveIntervalRayleighForm at hn
    rw [← waveIntervalGradient_norm_sq] at hn
    rw [← Real.sqrt_sq (norm_nonneg (g n).val.gradient)]
    exact Real.sqrt_le_sqrt
      ((show ‖(g n).val.gradient‖^2 ≤ B-lam+1 by linarith [heBound n]).trans (le_max_right _ _))
  · have he0 : Tendsto e atTop (𝓝 0) := by
      have ht : Tendsto (fun n : ℕ => (n : ℝ)+1) atTop atTop :=
        tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
      simpa only [e,one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp ht
    have ha : Tendsto (fun n => lam-e n) atTop (𝓝 lam) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := lam)).sub he0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le ha tendsto_const_nhds
      (fun n => (hg n).le) (fun n =>
        le_csSup (waveIntervalRayleigh_range_bddAbove hm hW) ⟨g n,rfl⟩)

private theorem waveDirichlet_weightedMass_tendsto {L B C : ℝ} {W : ℝ → ℝ}
    (hm : Measurable W) (hW : ∀ x, |W x| ≤ B) (g : ℕ → WaveDirichletSection L)
    (hC : ∀ n, ‖(g n).gradient‖ ≤ C) (u : WaveDirichletSection L)
    (hlim : Tendsto (fun n => (g n).gradient) atTop (𝓝 u.gradient)) :
    Tendsto (fun n => ∫ x, W x*((g n).value x)^2 ∂waveIntervalMeasure L) atTop
      (𝓝 (∫ x, W x*(u.value x)^2 ∂waveIntervalMeasure L)) := by
  let D := Real.sqrt ((waveIntervalMeasure L).real univ)*C
  have hB : 0 ≤ B := (abs_nonneg (W 0)).trans (hW 0)
  refine tendsto_integral_of_dominated_convergence (μ := waveIntervalMeasure L)
    (fun _ => B*D^2) (fun n => (waveIntervalRayleighForm_integrable hm hW (g n)).1.aestronglyMeasurable)
    (integrable_const _) ?_ ?_
  · intro n
    refine Eventually.of_forall fun x => ?_
    have h : |(g n).value x| ≤ D :=
      (waveInterval_integral_norm_le L (Iic x) (g n).gradient).trans
        (mul_le_mul_of_nonneg_left (hC n) (Real.sqrt_nonneg _))
    have hsq : ((g n).value x)^2 ≤ D^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
    simp only [norm_mul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ((g n).value x))]
    exact mul_le_mul (hW x) hsq (sq_nonneg _) hB
  · refine Eventually.of_forall fun x => ?_
    have hh := ((waveIntervalIntegral L (Iic x)).continuous.tendsto u.gradient).comp hlim
    have hv : Tendsto (fun n => (g n).value x) atTop (𝓝 (u.value x)) := hh
    exact (hv.pow 2).const_mul (W x)

/-- Attainment of the interval Rayleigh value in Lemma 4.2. The
maximizer has unit interval mass and a square-integrable gradient of
zero mean. The spectral value need not be nonnegative. -/
theorem waveIntervalLambda_attained {L B : ℝ} (hL : 0 < L)
    {W : ℝ → ℝ} (hm : Measurable W) (hW : ∀ x, |W x| ≤ B) :
    ∃ g : WaveDirichletSection L,
      (∫ x, (g.value x)^2 ∂waveIntervalMeasure L) = 1 ∧
      waveIntervalRayleighForm W g = waveIntervalLambda L W := by
  obtain ⟨g,C,hC,hgrad,hJ⟩ := waveInterval_exists_maximizingSequence hL hm hW
  obtain ⟨f,σ,hσ,hF⟩ := waveDirichlet_exists_uniform_subsequence
    (fun n => (g n).val) hC hgrad
  let G (n : ℕ) := g (σ n)
  have hJ' : Tendsto (fun n => waveIntervalRayleighForm W (G n).val) atTop
      (𝓝 (waveIntervalLambda L W)) := hJ.comp hσ.tendsto_atTop
  have hCauchy := waveDirichlet_gradient_cauchy hm hW G hF.cauchySeq hJ'
  obtain ⟨p,hp⟩ := cauchySeq_tendsto_of_complete hCauchy
  have hMean : (∫ x, p x ∂waveIntervalMeasure L) = 0 := by
    have hh := ((waveIntervalIntegral L univ).continuous.tendsto p).comp hp
    have he : (fun n => waveIntervalIntegral L univ (G n).val.gradient) = fun _ => 0 := by
      funext n
      rw [waveIntervalIntegral_apply,setIntegral_univ,(G n).val.integral_zero]
    have ht : Tendsto (fun n => waveIntervalIntegral L univ (G n).val.gradient) atTop
        (𝓝 (waveIntervalIntegral L univ p)) := hh
    rw [he,waveIntervalIntegral_apply,setIntegral_univ] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  let u : WaveDirichletSection L := ⟨p,hMean⟩
  have hMass := waveDirichlet_weightedMass_tendsto (W := fun _ => 1) (B := 1)
    measurable_const (by simp) (fun n => (G n).val) (fun n => hgrad (σ n)) u hp
  simp only [one_mul] at hMass
  have h1 : (fun n => ∫ x, ((G n).val.value x)^2 ∂waveIntervalMeasure L) = fun _ => 1 :=
    funext fun n => (G n).property
  rw [h1] at hMass
  have hPot := waveDirichlet_weightedMass_tendsto hm hW (fun n => (G n).val)
    (fun n => hgrad (σ n)) u hp
  have hKin : Tendsto (fun n => ‖(G n).val.gradient‖^2) atTop (𝓝 (‖u.gradient‖^2)) :=
    hp.norm.pow 2
  simp only [waveIntervalGradient_norm_sq] at hKin
  have hForm : Tendsto (fun n => waveIntervalRayleighForm W (G n).val) atTop
      (𝓝 (waveIntervalRayleighForm W u)) := hPot.sub hKin
  exact ⟨u,tendsto_nhds_unique hMass tendsto_const_nhds,tendsto_nhds_unique hForm hJ'⟩

end SWEColored
