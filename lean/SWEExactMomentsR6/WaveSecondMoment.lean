module

public import SWEExactMomentsR6.IntegratedPairing
public import SWEExactMomentsR6.WaveEndpointChaos
import Mathlib.Tactic

@[expose] public section
set_option autoImplicit false

open MeasureTheory Filter Set SWER6Amplitude
open scoped ENNReal Topology BigOperators

namespace SWEColored

variable {α β : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private theorem hasSum_sqNorm_with_const {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {a : ℕ → H} {u c : H} (hs : HasSum a (u - c))
    (hc : ∀ i, @inner ℝ _ _ c (a i) = 0)
    (ho : ∀ i j, i ≠ j → @inner ℝ _ _ (a i) (a j) = 0) :
    HasSum (fun k => ‖a k‖ ^ 2) (‖u‖ ^ 2 - ‖c‖ ^ 2) := by
  have hfinite (m : ℕ) :
      ‖c + ∑ k ∈ Finset.range m, a k‖ ^ 2 = ‖c‖ ^ 2 + ∑ k ∈ Finset.range m, ‖a k‖ ^ 2 := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hz : @inner ℝ _ _ (c + ∑ k ∈ Finset.range m, a k) (a m) = 0 := by
        rw [inner_add_left, sum_inner, hc]
        simp only [zero_add]
        exact Finset.sum_eq_zero fun k hk => ho _ _ (Finset.mem_range.1 hk).ne
      have hp : ‖(c + ∑ k ∈ Finset.range m, a k) + a m‖ ^ 2 =
          ‖c + ∑ k ∈ Finset.range m, a k‖ ^ 2 + ‖a m‖ ^ 2 := by
        simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_real hz
      rw [Finset.sum_range_succ, ← add_assoc, hp, ih, Finset.sum_range_succ, add_assoc]
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun _ => sq_nonneg _) _).2
  have hlimit : Tendsto (fun m => c + ∑ k ∈ Finset.range m, a k) atTop (𝓝 u) := by
    simpa only [add_sub_cancel] using (tendsto_const_nhds (x := c)).add hs.tendsto_sum_nat
  have h := (hlimit.norm.pow 2).sub_const (‖c‖ ^ 2)
  convert h using 1
  funext m
  rw [hfinite, add_sub_cancel_left]

private theorem degreeZero_eq_const (M : WaveMomentModel α β Ω P) :
    let _ := M.probability
    ∃ f : SymmetricFeatureTensor α β 0, M.symmetricWienerIntegral 0 f = Lp.const 2 P 1 := by
  let _ := M.probability
  let μ := featureTensorMeasure α β 0
  let _ : IsProbabilityMeasure μ := ⟨Measure.pi_empty_univ _⟩
  let g : FeatureTensor α β 0 := Lp.const 2 μ 1
  have hg : g ∈ SymmetricFeatureTensor α β 0 := by
    rw [mem_symmetricFeatureTensor]
    intro σ
    have hσ : σ = 1 := Equiv.ext fun i => Fin.elim0 i
    subst σ
    exact Lp.compMeasurePreserving_id_apply _
  refine ⟨⟨g, hg⟩, ?_⟩
  have hi : (∫ e, g e ∂μ) = 1 := by
    rw [integral_congr_ae (Lp.coeFn_const (p := 2) (μ := μ) (c := (1 : ℝ)))]
    change (∫ _ : Fin 0 → FeatureIndex, (1 : ℝ) ∂μ) = 1
    exact (integral_const (μ := μ) (1 : ℝ)).trans (by simp [Measure.real])
  change Lp.const 2 P (∫ e, g e ∂μ) = Lp.const 2 P 1
  rw [hi]

/-- The degree-zero Wiener integral realizes the constant one. -/
theorem WaveMomentModel.degreeZero_eq_const (M : WaveMomentModel α β Ω P) :
    let _ := M.probability
    ∃ f : SymmetricFeatureTensor α β 0, M.symmetricWienerIntegral 0 f = Lp.const 2 P 1 :=
  SWEColored.degreeZero_eq_const M

private theorem integral_abs_sq_eq_norm_sq {U : Ω → ℝ} (hU : MemLp U 2 P) :
    (∫ ω, |U ω| ^ 2 ∂P) = ‖hU.toLp U‖ ^ 2 := by
  have he : (fun ω => U ω ^ 2) =ᵐ[P] fun ω => (hU.toLp U) ω ^ 2 :=
    hU.coeFn_toLp.symm.mono fun ω h => congrArg (· ^ (2 : ℕ)) h
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [sq_abs]
  simpa only [RCLike.inner_apply, conj_trivial, pow_two] using integral_congr_ae he

private theorem fullCoefficient_sq {R : ℝ} (hR : 0 < R) (n : ℕ) :
    (R ^ (3 * (n : ℝ) / 2)) ^ (2 : ℕ) = R ^ (3 * n) := by
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hR.le]
  have he : 3 * (n : ℝ) / 2 * ((2 : ℕ) : ℝ) = ((3 * n : ℕ) : ℝ) := by
    push_cast
    ring
  rw [he, Real.rpow_natCast]

/-- Display (3.5) at (1,0). The series of squared chaos norms is summable,
and its real sum is the literal second moment of the model's full endpoint. -/
theorem WaveMomentModel.fullSecondMoment (M : WaveMomentModel α β Ω P)
    {hα : 0 < α} {hα₁ : α < 1} {hβ : 0 < β} {hβ₁ : β < 1}
    (hChaos : M.AttenuatedChaosExpansion hα hα₁ hβ hβ₁) (hW : M.WienerIsometry)
    {R : ℝ} (hR : 0 < R) :
    let coeff (n : ℕ) := R ^ (3 * n) * (n.factorial : ℝ) *
      ‖(symmetrizeFeatureTensor α β (orderedFeatureTensor hα hα₁ hβ hβ₁ hR n) :
        FeatureTensor α β n)‖ ^ 2
    HasSum (fun k : ℕ => coeff (k + 1))
      ((∫ ω, |M.endpoint (coloredCovariance α β) R ω| ^ 2 ∂P) - 1) := by
  let _ := M.probability
  let U := M.endpoint (coloredCovariance α β) R
  let c := Lp.const 2 P (1 : ℝ)
  let s (n : ℕ) := symmetrizeFeatureTensor α β (orderedFeatureTensor hα hα₁ hβ hβ₁ hR n)
  let a (k : ℕ) := (R ^ (3 * ((k + 1 : ℕ) : ℝ) / 2)) • M.symmetricWienerIntegral (k + 1) (s (k + 1))
  obtain ⟨hU, hs⟩ := M.fullChaosExpansion hChaos hR
  obtain ⟨f₀, hf₀⟩ := degreeZero_eq_const M
  have hc (i : ℕ) : @inner ℝ _ _ c (a i) = 0 := by
    unfold a
    rw [real_inner_smul_right, show c = M.symmetricWienerIntegral 0 f₀ from hf₀.symm,
      hW.1 0 (i+1) (by omega), mul_zero]
  have ho (i j : ℕ) (hij : i ≠ j) : @inner ℝ _ _ (a i) (a j) = 0 := by
    unfold a
    rw [real_inner_smul_left, real_inner_smul_right, hW.1 (i+1) (j+1) (by omega), mul_zero, mul_zero]
  have hs' : HasSum a (hU.toLp U - c) := hs
  have h := hasSum_sqNorm_with_const hs' hc ho
  have hnorm (n : ℕ) :
      ‖M.symmetricWienerIntegral n (s n)‖ ^ 2 =
        (n.factorial : ℝ) * ‖(s n : FeatureTensor α β n)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hW.2, real_inner_self_eq_norm_sq]
  have ha (k : ℕ) :
      ‖a k‖ ^ 2 = R ^ (3 * (k+1)) * ((k+1).factorial : ℝ) *
        ‖(s (k+1) : FeatureTensor α β (k+1))‖ ^ 2 := by
    unfold a
    rw [norm_smul, mul_pow, Real.norm_of_nonneg (Real.rpow_nonneg hR.le _),
      fullCoefficient_sq hR, hnorm, mul_assoc]
  have hn : ‖c‖ ^ 2 = 1 := by
    dsimp [c]
    rw [Lp.norm_const' (p := 2) (μ := P) (c := (1 : ℝ)) (by norm_num) (by norm_num)]
    simp [Measure.real]
  simpa only [ha, hn, integral_abs_sq_eq_norm_sq hU] using h

private theorem diagonalFeatureTransform {n : ℕ} {R : ℝ} (hR : 0 < R)
    (e : Fin n → FeatureIndex) :
    Integrable (fun ξ => diagonalChainKernel R ξ *
      ∏ j : Fin n, observationFeature (ξ j) (e j)) (orderedChainMeasure (Ici 0) n) ∧
    featureTensorTransform (diagonalChainKernel R) e =
      ∑ σ : Equiv.Perm (Fin n), orderedFeatureKernel n R (fun j => e (σ j)) := by
  classical
  let A := Fin n → ℝ × ℝ
  let μ := orderedChainMeasure (Ici 0) n
  let F (σ : Equiv.Perm (Fin n)) (ξ : A) :=
    orderedWaveKernel R (fun j => ξ (σ j)) (1, 0) *
      ∏ j : Fin n, observationFeature (ξ j) (e j)
  let G (σ : Equiv.Perm (Fin n)) (ξ : A) :=
    orderedWaveKernel R ξ (1, 0) * ∏ j : Fin n, observationFeature (ξ j) (e (σ j))
  have hcomp (σ : Equiv.Perm (Fin n)) (ξ : A) :
      F σ ξ = G σ (fun j => ξ (σ j)) := by
    unfold F G
    congr 1
    exact (Fintype.prod_equiv σ _ _ (fun _ => rfl)).symm
  have hgi (σ : Equiv.Perm (Fin n)) : Integrable (G σ) μ :=
    orderedFeatureKernel_integrable n hR (fun j => e (σ j))
  have hfi (σ : Equiv.Perm (Fin n)) : Integrable (F σ) μ := by
    rw [show F σ = (G σ) ∘ (fun ξ : A => fun j => ξ (σ j)) from funext (hcomp σ)]
    exact (measurePreserving_chainPerm (Ici 0) σ).integrable_comp_of_integrable (hgi σ)
  have hsum (ξ : A) : diagonalChainKernel R ξ *
      (∏ j : Fin n, observationFeature (ξ j) (e j)) = ∑ σ, F σ ξ := by
    simp only [diagonalChainKernel, F, Finset.sum_mul]
  constructor
  · simp_rw [hsum]
    exact integrable_finsetSum _ (fun σ _ => hfi σ)
  · unfold featureTensorTransform
    simp_rw [hsum]
    rw [integral_finsetSum _ (fun σ _ => hfi σ)]
    apply Finset.sum_congr rfl
    intro σ _
    let a := MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ × ℝ) σ.symm
    have heq : (fun ξ : A => fun j => ξ (σ j)) = a := by
      funext ξ j
      simpa only [a, Equiv.symm_apply_apply] using
        (MeasurableEquiv.piCongrLeft_apply_apply σ.symm
          (β := fun _ : Fin n => ℝ × ℝ) ξ (σ j)).symm
    have hp : MeasurePreserving a μ μ := heq ▸ measurePreserving_chainPerm (Ici 0) σ
    calc
      _ = ∫ ξ, G σ (a ξ) ∂μ := integral_congr_ae
        (Filter.Eventually.of_forall fun ξ => (hcomp σ ξ).trans (congrArg (G σ) (congrFun heq ξ)))
      _ = ∫ ξ, G σ ξ ∂μ := hp.integral_comp' (G σ)
      _ = _ := rfl

/-- The diagonal coefficient is the squared norm of the symmetrized tensor
multiplied by the two factorials from summing both permutations. -/
theorem diagonalPairingCoefficient_eq_symmetrizedFeatureNorm {α β R : ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (hβ : 0 < β) (hβ₁ : β < 1) (hR : 0 < R) (n : ℕ) :
    diagonalPairingCoefficient n R (coloredCovariance α β) =
      ENNReal.ofReal (((n.factorial : ℝ) ^ 2) *
        ‖(symmetrizeFeatureTensor α β (orderedFeatureTensor hα hα₁ hβ hβ₁ hR n) :
          FeatureTensor α β n)‖ ^ 2) := by
  let μ := featureTensorMeasure α β n
  let s : FeatureTensor α β n :=
    symmetrizeFeatureTensor α β (orderedFeatureTensor hα hα₁ hβ hβ₁ hR n)
  let f := diagonalChainKernel (n := n) R
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  have hae : featureTensorTransform f =ᵐ[μ] fun e => (n.factorial : ℝ) * s e := by
    filter_upwards [symmetrizedOrderedFeatureTensor_coeFn hα hα₁ hβ hβ₁ hR n] with e he
    change s e = (n.factorial : ℝ)⁻¹ *
      ∑ σ : Equiv.Perm (Fin n), orderedFeatureKernel n R (fun j => e (σ j)) at he
    rw [(diagonalFeatureTransform hR e).2, he, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]
  have hs : MemLp (fun e => (n.factorial : ℝ) * s e) 2 μ :=
    (Lp.memLp s).const_mul _
  have hi : Integrable (fun e => ((n.factorial : ℝ) * s e) ^ 2) μ := hs.integrable_sq
  have hnorm : (∫ e, (s e) ^ 2 ∂μ) = ‖s‖ ^ 2 := by
    change (∫ e, (s e) ^ 2 ∂featureTensorMeasure α β n) = _
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [RCLike.inner_apply, conj_trivial, pow_two]
  calc
    _ = ∫⁻ e, ENNReal.ofReal (featureTensorTransform f e ^ 2) ∂μ := by
      exact (lintegral_featureTensorTransform_sq hα hβ (measurable_diagonalChainKernel n R)
        (diagonalChainKernel_nonneg hR) (fun e => (diagonalFeatureTransform hR e).1)).symm
    _ = ∫⁻ e, ENNReal.ofReal (((n.factorial : ℝ) * s e) ^ 2) ∂μ :=
      lintegral_congr_ae (hae.mono fun _ h => congrArg (fun x : ℝ => ENNReal.ofReal (x ^ 2)) h)
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
      simp_rw [mul_pow]
      rw [integral_const_mul, hnorm]

/-- The actual full second moment agrees with M_R for the full covariance. -/
theorem WaveMomentModel.fullSecondMoment_eq_pairingMomentSeries (M : WaveMomentModel α β Ω P)
    {hα : 0 < α} {hα₁ : α < 1} {hβ : 0 < β} {hβ₁ : β < 1}
    (hChaos : M.AttenuatedChaosExpansion hα hα₁ hβ hβ₁) (hW : M.WienerIsometry)
    {R : ℝ} (hR : 0 < R) :
    (∫⁻ ω, ENNReal.ofReal (|M.endpoint (coloredCovariance α β) R ω| ^ 2) ∂P) =
      pairingMomentSeries R (coloredCovariance α β) := by
  let U := M.endpoint (coloredCovariance α β) R
  let c (n : ℕ) := R ^ (3 * n) * (n.factorial : ℝ) *
    ‖(symmetrizeFeatureTensor α β (orderedFeatureTensor hα hα₁ hβ hβ₁ hR n) :
      FeatureTensor α β n)‖ ^ 2
  obtain ⟨hU, _⟩ := M.fullChaosExpansion hChaos hR
  have hs : HasSum (fun k : ℕ => c (k+1)) ((∫ ω, |U ω| ^ 2 ∂P) - 1) :=
    M.fullSecondMoment hChaos hW hR
  have hn (k : ℕ) : 0 ≤ c (k+1) := by
    unfold c
    positivity
  have hi : Integrable (fun ω => |U ω| ^ 2) P := by
    simpa only [sq_abs] using hU.integrable_sq
  have he : (∫ ω, |U ω| ^ 2 ∂P) = 1 + ∑' k : ℕ, c (k+1) := by
    rw [hs.tsum_eq]
    ring
  change (∫⁻ ω, ENNReal.ofReal (|U ω| ^ 2) ∂P) = _
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun _ => sq_nonneg _),
    he, ENNReal.ofReal_add zero_le_one (tsum_nonneg hn), ENNReal.ofReal_one,
    ENNReal.ofReal_tsum_of_nonneg hn hs.summable, pairingMomentSeries]
  congr 1
  apply tsum_congr
  intro k
  rw [diagonalPairingCoefficient_eq_symmetrizedFeatureNorm hα hα₁ hβ hβ₁ hR,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold c
  have hf : ((k+1).factorial : ℝ) ≠ 0 := by positivity
  field_simp

end SWEColored
