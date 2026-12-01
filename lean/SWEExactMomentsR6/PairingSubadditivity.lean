module

public import SWEExactMomentsR6.ChainDeletion
public import SWEExactMomentsR6.WaveCutoffTail
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

@[expose] public section
set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SWEColored

private theorem diagonalChainKernel_perm {n : ℕ} (R : ℝ) (p : Fin n → ℝ × ℝ)
    (σ : Equiv.Perm (Fin n)) :
    diagonalChainKernel R (p ∘ σ) = diagonalChainKernel R p := by
  unfold diagonalChainKernel
  exact Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun _ => rfl

private theorem measurePreserving_finAppend {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (n m : ℕ) :
    MeasurePreserving (fun p : (Fin n → X) × (Fin m → X) => Fin.append p.1 p.2)
      ((Measure.pi fun _ : Fin n => μ).prod (Measure.pi fun _ : Fin m => μ))
      (Measure.pi fun _ : Fin (n + m) => μ) := by
  let s := (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin m => X)).symm
  let t := MeasurableEquiv.piCongrLeft (fun _ : Fin (n + m) => X) finSumFinEquiv
  have h := (measurePreserving_piCongrLeft (fun _ : Fin (n + m) => μ) finSumFinEquiv).comp
    (measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin n ⊕ Fin m => μ))
  convert h using 1
  funext p i
  change Fin.append p.1 p.2 i = t (s p) i
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  cases i with
  | inl i => exact Fin.append_left _ _ _
  | inr i => exact Fin.append_right _ _ _

private abbrev WavePoint := ℝ × ℝ

private noncomputable def wavePointMeasure : Measure WavePoint :=
  ((volume : Measure ℝ).restrict (Ici 0)).prod volume

private noncomputable def pairedChainMeasure (n : ℕ) : Measure (Fin n → WavePoint × WavePoint) :=
  Measure.pi fun _ => wavePointMeasure.prod wavePointMeasure

private theorem wavePointMeasure_sigmaFinite : SigmaFinite wavePointMeasure := by
  unfold wavePointMeasure
  infer_instance

private theorem measurePreserving_pairedChains (n : ℕ) :
    MeasurePreserving (MeasurableEquiv.arrowProdEquivProdArrow WavePoint WavePoint (Fin n))
      (pairedChainMeasure n)
      ((orderedChainMeasure (Ici 0) n).prod (orderedChainMeasure (Ici 0) n)) := by
  have := wavePointMeasure_sigmaFinite
  exact measurePreserving_arrowProdEquivProdArrow WavePoint WavePoint (Fin n)
    (fun _ => wavePointMeasure) (fun _ => wavePointMeasure)

private def pairDisplacement (q : WavePoint × WavePoint) : WavePoint :=
  (q.1.1 - q.2.1, q.1.2 - q.2.2)

private theorem measurable_pairDisplacement : Measurable pairDisplacement :=
  (measurable_fst.fst.sub measurable_snd.fst).prodMk (measurable_fst.snd.sub measurable_snd.snd)

private noncomputable def chainPairWeight {n : ℕ} (R : ℝ)
    (p : Fin n → WavePoint × WavePoint) : ℝ≥0∞ :=
  ENNReal.ofReal (diagonalChainKernel R (Prod.fst ∘ p)) *
    ENNReal.ofReal (diagonalChainKernel R (Prod.snd ∘ p))

private theorem measurable_chainPairWeight (n : ℕ) (R : ℝ) :
    Measurable (chainPairWeight (n := n) R) := by
  have h₁ : Measurable (fun p : Fin n → WavePoint × WavePoint => Prod.fst ∘ p) :=
    measurable_pi_iff.2 fun i => measurable_fst.comp (measurable_pi_apply i)
  have h₂ : Measurable (fun p : Fin n → WavePoint × WavePoint => Prod.snd ∘ p) :=
    measurable_pi_iff.2 fun i => measurable_snd.comp (measurable_pi_apply i)
  exact (((measurable_diagonalChainKernel n R).comp h₁).ennreal_ofReal).mul
    (((measurable_diagonalChainKernel n R).comp h₂).ennreal_ofReal)

private theorem diagonalPairingCoefficient_eq_paired (n : ℕ) (R : ℝ)
    {ρ : WavePoint → ℝ≥0∞} (hρ : Measurable ρ) :
    diagonalPairingCoefficient n R ρ =
      ∫⁻ p, chainPairWeight R p * ∏ i, ρ (pairDisplacement (p i)) ∂pairedChainMeasure n := by
  exact ((measurePreserving_pairedChains n).lintegral_comp
    (measurable_diagonalPairingIntegrand n R ρ hρ)).symm

private theorem diagonalChainKernel_equiv {n m : ℕ} (R : ℝ) (p : Fin m → WavePoint)
    (e : Fin n ≃ Fin m) :
    diagonalChainKernel R (p ∘ e) = diagonalChainKernel R p := by
  have h : n = m := by simpa using Fintype.card_congr e
  subst m
  exact diagonalChainKernel_perm R p e

private theorem chainPairWeight_equiv {n m : ℕ} (R : ℝ) (p : Fin m → WavePoint × WavePoint)
    (e : Fin n ≃ Fin m) : chainPairWeight R (p ∘ e) = chainPairWeight R p := by
  simp only [chainPairWeight, ← Function.comp_assoc, diagonalChainKernel_equiv]

private theorem comp_finAppend {n m : ℕ} {X Y : Type*} (g : X → Y)
    (p : Fin n → X) (q : Fin m → X) :
    g ∘ Fin.append p q = Fin.append (g ∘ p) (g ∘ q) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Function.comp_apply, Fin.append_left]
  · simp only [Function.comp_apply, Fin.append_right]

private theorem chainPairWeight_append_le {n m : ℕ} {R : ℝ} (hR : 0 < R)
    (p : Fin n → WavePoint × WavePoint) (q : Fin m → WavePoint × WavePoint) :
    chainPairWeight R (Fin.append p q) ≤ chainPairWeight R p * chainPairWeight R q := by
  simp only [chainPairWeight, comp_finAppend]
  refine (mul_le_mul'
    (ENNReal.ofReal_le_ofReal (diagonalChainKernel_append_le hR (Prod.fst ∘ p) (Prod.fst ∘ q)))
    (ENNReal.ofReal_le_ofReal (diagonalChainKernel_append_le hR (Prod.snd ∘ p) (Prod.snd ∘ q)))).trans ?_
  rw [ENNReal.ofReal_mul (diagonalChainKernel_nonneg hR _),
    ENNReal.ofReal_mul (diagonalChainKernel_nonneg hR _)]
  apply le_of_eq
  ac_rfl

private noncomputable def pairedIntegrand {n : ℕ} (R : ℝ) (ρ : WavePoint → ℝ≥0∞)
    (p : Fin n → WavePoint × WavePoint) : ℝ≥0∞ :=
  chainPairWeight R p * ∏ i, ρ (pairDisplacement (p i))

private theorem measurable_pairedIntegrand {n : ℕ} (R : ℝ)
    {ρ : WavePoint → ℝ≥0∞} (hρ : Measurable ρ) :
    Measurable (pairedIntegrand (n := n) R ρ) :=
  (measurable_chainPairWeight n R).mul
    (Finset.measurable_prod _ fun i _ => hρ.comp
      (measurable_pairDisplacement.comp (measurable_pi_apply i)))

private noncomputable def mixedPairingIntegrand {n : ℕ} (R : ℝ) (ρ σ : WavePoint → ℝ≥0∞)
    (s : Finset (Fin n)) (p : Fin n → WavePoint × WavePoint) : ℝ≥0∞ :=
  chainPairWeight R p * ((∏ i ∈ s, ρ (pairDisplacement (p i))) *
    ∏ i ∈ sᶜ, σ (pairDisplacement (p i)))

private theorem measurable_mixedPairingIntegrand {n : ℕ} (R : ℝ)
    {ρ σ : WavePoint → ℝ≥0∞} (hρ : Measurable ρ) (hσ : Measurable σ)
    (s : Finset (Fin n)) : Measurable (mixedPairingIntegrand R ρ σ s) :=
  (measurable_chainPairWeight n R).mul
    ((Finset.measurable_prod _ fun i _ => hρ.comp
      (measurable_pairDisplacement.comp (measurable_pi_apply i))).mul
    (Finset.measurable_prod _ fun i _ => hσ.comp
      (measurable_pairDisplacement.comp (measurable_pi_apply i))))

private noncomputable def subsetChainEquiv {n : ℕ} (s : Finset (Fin n)) :
    Fin (s.card + sᶜ.card) ≃ Fin n :=
  finSumFinEquiv.symm.trans
    ((Equiv.sumCongr s.equivFin.symm (sᶜ.equivFin.symm.trans (Equiv.subtypeEquivRight fun _ => Finset.mem_compl))).trans
      (Equiv.sumCompl (· ∈ s)))

private theorem subsetChainEquiv_castAdd {n : ℕ} (s : Finset (Fin n)) (i : s) :
    subsetChainEquiv s (Fin.castAdd sᶜ.card (s.equivFin i)) = i := by
  simp [subsetChainEquiv]

private theorem subsetChainEquiv_natAdd {n : ℕ} (s : Finset (Fin n)) (i : (sᶜ : Finset (Fin n))) :
    subsetChainEquiv s (Fin.natAdd s.card (sᶜ.equivFin i)) = i := by
  simp [subsetChainEquiv]

private theorem lintegral_mixedPairingIntegrand_le {n : ℕ} {R : ℝ} (hR : 0 < R)
    {ρ σ : WavePoint → ℝ≥0∞} (hρ : Measurable ρ) (hσ : Measurable σ)
    (s : Finset (Fin n)) :
    (∫⁻ p, mixedPairingIntegrand R ρ σ s p ∂pairedChainMeasure n) ≤
      diagonalPairingCoefficient s.card R ρ * diagonalPairingCoefficient sᶜ.card R σ := by
  classical
  have := wavePointMeasure_sigmaFinite
  let k := s.card
  let l := sᶜ.card
  let e := subsetChainEquiv s
  let X := WavePoint × WavePoint
  let μ := wavePointMeasure.prod wavePointMeasure
  let join (c : (Fin k → X) × (Fin l → X)) : Fin n → X :=
    Fin.append c.1 c.2 ∘ e.symm
  have hmeasure : MeasurePreserving join ((pairedChainMeasure k).prod (pairedChainMeasure l))
      (pairedChainMeasure n) := by
    have hm := measurePreserving_piCongrLeft (fun _ : Fin n => μ) e
    have h :
        (MeasurableEquiv.piCongrLeft (fun _ : Fin n => X) e :
          (Fin (k+l) → X) → Fin n → X) = fun p => p ∘ e.symm := by
      funext p i
      obtain ⟨j, rfl⟩ := e.surjective i
      rw [MeasurableEquiv.piCongrLeft_apply_apply]
      simp
    rw [h] at hm
    exact hm.comp (measurePreserving_finAppend μ k l)
  rw [← hmeasure.lintegral_comp (measurable_mixedPairingIntegrand R hρ hσ s)]
  have hle (c : (Fin k → X) × (Fin l → X)) :
      mixedPairingIntegrand R ρ σ s (join c) ≤
        pairedIntegrand R ρ c.1 * pairedIntegrand R σ c.2 := by
    have hleft :
        (∏ i ∈ s, ρ (pairDisplacement (join c i))) =
          ∏ j : Fin k, ρ (pairDisplacement (c.1 j)) := by
      rw [← Finset.prod_coe_sort]
      apply Fintype.prod_equiv s.equivFin
      intro i
      have hi : e.symm i = Fin.castAdd l (s.equivFin i) :=
        e.symm_apply_eq.mpr (subsetChainEquiv_castAdd s i).symm
      simp only [join, Function.comp_apply, hi, Fin.append_left]
    have hright :
        (∏ i ∈ sᶜ, σ (pairDisplacement (join c i))) =
          ∏ j : Fin l, σ (pairDisplacement (c.2 j)) := by
      rw [← Finset.prod_coe_sort]
      apply Fintype.prod_equiv sᶜ.equivFin
      intro i
      have hi : e.symm i = Fin.natAdd k (sᶜ.equivFin i) :=
        e.symm_apply_eq.mpr (subsetChainEquiv_natAdd s i).symm
      simp only [join, Function.comp_apply, hi, Fin.append_right]
    rw [mixedPairingIntegrand, hleft, hright]
    have hw : chainPairWeight R (join c) ≤ chainPairWeight R c.1 * chainPairWeight R c.2 := by
      change chainPairWeight R (Fin.append c.1 c.2 ∘ e.symm) ≤ _
      rw [chainPairWeight_equiv]
      exact chainPairWeight_append_le hR _ _
    refine (mul_le_mul' hw le_rfl).trans_eq ?_
    unfold pairedIntegrand
    ac_rfl
  refine (lintegral_mono hle).trans_eq ?_
  have : SigmaFinite (pairedChainMeasure l) := by unfold pairedChainMeasure; infer_instance
  rw [lintegral_prod_mul (measurable_pairedIntegrand R hρ).aemeasurable
    (measurable_pairedIntegrand R hσ).aemeasurable,
    diagonalPairingCoefficient_eq_paired k R hρ, diagonalPairingCoefficient_eq_paired l R hσ]
  rfl

private theorem diagonalPairingCoefficient_add_le (n : ℕ) {R : ℝ} (hR : 0 < R)
    {ρ σ : WavePoint → ℝ≥0∞} (hρ : Measurable ρ) (hσ : Measurable σ) :
    diagonalPairingCoefficient n R (ρ + σ) ≤
      ∑ k ∈ Finset.range (n+1), (n.choose k : ℝ≥0∞) *
        (diagonalPairingCoefficient k R ρ * diagonalPairingCoefficient (n-k) R σ) := by
  classical
  have he (p : Fin n → WavePoint × WavePoint) :
      chainPairWeight R p * (∏ i, (ρ + σ) (pairDisplacement (p i))) =
        ∑ s : Finset (Fin n), mixedPairingIntegrand R ρ σ s p := by
    simp only [Pi.add_apply, Fintype.prod_add, Finset.mul_sum, mixedPairingIntegrand]
  rw [diagonalPairingCoefficient_eq_paired n R (hρ.add hσ)]
  simp_rw [he]
  rw [lintegral_finsetSum _ (fun s _ => measurable_mixedPairingIntegrand R hρ hσ s)]
  refine (Finset.sum_le_sum (fun s _ => lintegral_mixedPairingIntegrand_le hR hρ hσ s)).trans_eq ?_
  let f (k : ℕ) := diagonalPairingCoefficient k R ρ * diagonalPairingCoefficient (n-k) R σ
  simp only [Finset.card_compl, Fintype.card_fin]
  change (∑ s : Finset (Fin n), f s.card) = ∑ k ∈ Finset.range (n+1), (n.choose k : ℝ≥0∞) * f k
  have hs := Finset.sum_powerset_apply_card f (x := (Finset.univ : Finset (Fin n)))
  simpa only [Finset.powerset_univ, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hs

private noncomputable def normalizedPairingCoefficient (n : ℕ) (R : ℝ)
    (ρ : WavePoint → ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal (R ^ (3*n) / (n.factorial : ℝ)) * diagonalPairingCoefficient n R ρ

private theorem normalizedPairingCoefficient_zero (R : ℝ) {ρ : WavePoint → ℝ≥0∞}
    (hρ : Measurable ρ) : normalizedPairingCoefficient 0 R ρ = 1 := by
  have := wavePointMeasure_sigmaFinite
  rw [normalizedPairingCoefficient, diagonalPairingCoefficient_eq_paired 0 R hρ]
  simp [chainPairWeight, diagonalChainKernel, SWER6Amplitude.orderedWaveKernel, pairedChainMeasure]

private theorem pairingMomentSeries_eq_tsum (R : ℝ) {ρ : WavePoint → ℝ≥0∞}
    (hρ : Measurable ρ) :
    pairingMomentSeries R ρ = ∑' n, normalizedPairingCoefficient n R ρ := by
  rw [tsum_eq_zero_add' ENNReal.summable, normalizedPairingCoefficient_zero R hρ]
  rfl

private theorem normalize_choose {n k : ℕ} (hk : k ≤ n) {R : ℝ} (hR : 0 < R) :
    ENNReal.ofReal (R ^ (3*n) / (n.factorial : ℝ)) * (n.choose k : ℝ≥0∞) =
      ENNReal.ofReal (R ^ (3*k) / (k.factorial : ℝ)) *
        ENNReal.ofReal (R ^ (3*(n-k)) / ((n-k).factorial : ℝ)) := by
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hfactorial :
      (n.choose k : ℝ) * (k.factorial : ℝ) * ((n-k).factorial : ℝ) = (n.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have he : 3*n = 3*k + 3*(n-k) := by omega
  rw [he, pow_add]
  field_simp
  rw [← hfactorial]

private theorem normalizedPairingCoefficient_add_le (n : ℕ) {R : ℝ} (hR : 0 < R)
    {ρ σ : WavePoint → ℝ≥0∞} (hρ : Measurable ρ) (hσ : Measurable σ) :
    normalizedPairingCoefficient n R (ρ + σ) ≤
      ∑ k ∈ Finset.range (n+1),
        normalizedPairingCoefficient k R ρ * normalizedPairingCoefficient (n-k) R σ := by
  unfold normalizedPairingCoefficient
  refine (mul_le_mul' le_rfl (diagonalPairingCoefficient_add_le n hR hρ hσ)).trans_eq ?_
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [← mul_assoc, normalize_choose (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) hR]
  ac_rfl

/-- Lemma 5.14, in extended nonnegative reals, for the actual diagonal
pairing series. This inequality is valid before any finiteness proof. -/
theorem pairingMomentSeries_add_le_mul {R : ℝ} (hR : 0 < R)
    {ρ σ : ℝ × ℝ → ℝ≥0∞} (hρ : Measurable ρ) (hσ : Measurable σ) :
    pairingMomentSeries R (ρ + σ) ≤ pairingMomentSeries R ρ * pairingMomentSeries R σ := by
  let f := fun n => normalizedPairingCoefficient n R ρ
  let g := fun n => normalizedPairingCoefficient n R σ
  rw [pairingMomentSeries_eq_tsum R (hρ.add hσ), pairingMomentSeries_eq_tsum R hρ,
    pairingMomentSeries_eq_tsum R hσ]
  calc
    _ ≤ ∑' n, ∑ k ∈ Finset.range (n+1), f k * g (n-k) :=
      ENNReal.tsum_le_tsum (fun n => normalizedPairingCoefficient_add_le n hR hρ hσ)
    _ = ∑' n, ∑ p ∈ Finset.antidiagonal n, f p.1 * g p.2 := by
      apply tsum_congr
      intro n
      exact (Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k l => f k * g l) n).symm
    _ = ∑' p : ℕ × ℕ, f p.1 * g p.2 := by
      rw [← Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq
        (fun p : ℕ × ℕ => f p.1 * g p.2)]
      rw [ENNReal.tsum_sigma' _]
      apply tsum_congr
      intro n
      rw [tsum_fintype]
      change _ = ∑ p : ↥(Finset.antidiagonal n), f (p : ℕ × ℕ).1 * g (p : ℕ × ℕ).2
      exact (Finset.sum_finset_coe (fun p : ℕ × ℕ => f p.1 * g p.2)
        (Finset.antidiagonal n)).symm
    _ = _ := by
      rw [ENNReal.tsum_prod' (f := fun p : ℕ × ℕ => f p.1 * g p.2)]
      simp_rw [ENNReal.tsum_mul_left]
      rw [ENNReal.tsum_mul_right]

/-- The extended series form of the cutoff log split, before finiteness is used. -/
theorem pairingMomentSeries_cutoff_le_mul (α β : ℝ) {N : ℕ} (hN : 2 ≤ N)
    {R : ℝ} (hR : 0 < R) :
    pairingMomentSeries R (coloredCovariance α β) ≤
      pairingMomentSeries R (cutoffCovariance α β N) *
      pairingMomentSeries R (covarianceTail α β N) := by
  have hsum : cutoffCovariance α β N + covarianceTail α β N = coloredCovariance α β :=
    funext (cutoff_add_covarianceTail hN α β)
  rw [← hsum]
  exact pairingMomentSeries_add_le_mul hR (measurable_cutoffCovariance α β N)
    (measurable_covarianceTail α β N)

/-- The rough upper bound guarantees finiteness when taking real logarithms
in (5.13). The product estimate itself does not use the rough upper bound. -/
theorem cutoffLogSplit_of_rough (hrough : RoughMomentBound) : CutoffLogSplit := by
  intro α β hα hβ N hN R hR
  obtain ⟨C, K, _, _, hbound⟩ := pairingMomentSeries_full_rough hα.1 hα.2 hβ.1 hβ.2 hrough
  have hfull : pairingMomentSeries R (coloredCovariance α β) < ∞ :=
    (hbound R hR).trans_lt ENNReal.ofReal_lt_top
  obtain ⟨hcut, htail⟩ := cutoff_pairingMomentSeries_finite hα hβ hrough hN hR
  have hpos (Q : WavePoint → ℝ≥0∞) (hfin : pairingMomentSeries R Q < ∞) :
      0 < (pairingMomentSeries R Q).toReal := by
    have h := ENNReal.toReal_mono hfin.ne (one_le_pairingMomentSeries R Q)
    exact zero_lt_one.trans_le (by simpa only [ENNReal.toReal_one] using h)
  rw [← Real.log_mul (hpos _ hcut).ne' (hpos _ htail).ne', ← ENNReal.toReal_mul]
  exact Real.log_le_log (hpos _ hfull)
    (ENNReal.toReal_mono (ENNReal.mul_ne_top hcut.ne htail.ne)
      (pairingMomentSeries_cutoff_le_mul α β hN hR))

end SWEColored
