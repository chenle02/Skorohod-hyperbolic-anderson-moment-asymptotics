module

public import SWEExactMomentsR6.SecondMomentSeries
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

@[expose] public section
set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SWEColored

open SWER6Amplitude

/-- A coordinate permutation preserves the product measure of one chain. -/
theorem measurePreserving_chainPerm {n : ℕ} (S : Set ℝ) (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun points : Fin n → ℝ × ℝ => fun j => points (σ j))
      (orderedChainMeasure S n) (orderedChainMeasure S n) := by
  let μ : Measure (ℝ × ℝ) := ((volume : Measure ℝ).restrict S).prod volume
  have hp := measurePreserving_piCongrLeft (fun _ : Fin n => μ) σ.symm
  have h : (fun points : Fin n → ℝ × ℝ => fun j => points (σ j)) =
      MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ × ℝ) σ.symm := by
    funext p j
    simpa only [Equiv.symm_apply_apply] using
      (MeasurableEquiv.piCongrLeft_apply_apply σ.symm
        (β := fun _ : Fin n => ℝ × ℝ) p (σ j)).symm
  rw [h]
  exact hp

/-- Two ordered kernels with independent orderings and a chosen covariance matching. -/
noncomputable def orderedPairingIntegrand {n : ℕ} (R : ℝ) (ρ : ℝ × ℝ → ℝ≥0∞)
    (σ τ π : Equiv.Perm (Fin n))
    (chains : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ)) : ℝ≥0∞ :=
  ENNReal.ofReal (orderedWaveKernel R (fun j => chains.1 (σ j)) (1, 0)) *
    ENNReal.ofReal (orderedWaveKernel R (fun j => chains.2 (τ j)) (1, 0)) *
      ∏ j : Fin n, ρ (((chains.1 j).1 - (chains.2 (π j)).1),
                     ((chains.1 j).2 - (chains.2 (π j)).2))

theorem measurable_orderedPairingIntegrand {n : ℕ} (R : ℝ) (ρ : ℝ × ℝ → ℝ≥0∞)
    (hρ : Measurable ρ) (σ τ π : Equiv.Perm (Fin n)) :
    Measurable (orderedPairingIntegrand R ρ σ τ π) := by
  have hk (ω : Equiv.Perm (Fin n)) :
      Measurable (fun f : Fin n → ℝ × ℝ =>
        ENNReal.ofReal (orderedWaveKernel R (fun j => f (ω j)) (1, 0))) := by
    have hp : Measurable (fun f : Fin n → ℝ × ℝ => fun j : Fin n => f (ω j)) :=
      measurable_pi_iff.2 fun j => measurable_pi_apply (ω j)
    exact ((measurable_orderedWaveKernel n R).comp
      (hp.prodMk measurable_const)).ennreal_ofReal
  unfold orderedPairingIntegrand
  refine (((hk σ).comp measurable_fst).mul ((hk τ).comp measurable_snd)).mul
    (Finset.measurable_prod _ (fun j _ => ?_))
  apply hρ.comp
  have hleft := (measurable_pi_apply j).comp
    (measurable_fst : Measurable (Prod.fst : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ) →
      Fin n → ℝ × ℝ))
  have hright := (measurable_pi_apply (π j)).comp
    (measurable_snd : Measurable (Prod.snd : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ) →
      Fin n → ℝ × ℝ))
  exact (hleft.fst.sub hright.fst).prodMk (hleft.snd.sub hright.snd)

/-- Reindexing the two chain variables transfers their permutations to the
single relative covariance matching. -/
theorem orderedPairing_lintegral_reindex {n : ℕ} (R : ℝ) (ρ : ℝ × ℝ → ℝ≥0∞)
    (hρ : Measurable ρ) (σ τ : Equiv.Perm (Fin n)) :
    (∫⁻ c, orderedPairingIntegrand R ρ σ τ 1 c ∂
      (orderedChainMeasure (Ici 0) n).prod (orderedChainMeasure (Ici 0) n)) =
    ∫⁻ c, orderedPairingIntegrand R ρ 1 1 (τ⁻¹ * σ) c ∂
      (orderedChainMeasure (Ici 0) n).prod (orderedChainMeasure (Ici 0) n) := by
  let μ := orderedChainMeasure (Ici 0) n
  have : SigmaFinite μ := by
    unfold μ orderedChainMeasure
    infer_instance
  let perm (ω : Equiv.Perm (Fin n)) (f : Fin n → ℝ × ℝ) : Fin n → ℝ × ℝ :=
    fun j => f (ω j)
  let e := Prod.map (perm σ) (perm τ)
  have hm : MeasurePreserving e (μ.prod μ) (μ.prod μ) :=
    (measurePreserving_chainPerm (Ici 0) σ).prod (measurePreserving_chainPerm (Ici 0) τ)
  have hp : orderedPairingIntegrand R ρ σ τ 1 =
      fun c => orderedPairingIntegrand R ρ 1 1 (τ⁻¹ * σ) (e c) := by
    funext c
    simp only [orderedPairingIntegrand, e, Prod.map_fst, Prod.map_snd, Equiv.Perm.one_apply, perm]
    congr 1
    have hcomp (j : Fin n) : τ ((τ⁻¹ * σ) j) = σ j := by
      rw [← Equiv.Perm.mul_apply, mul_inv_cancel_left]
    apply Fintype.prod_equiv σ.symm
    intro j
    simp only [hcomp, Equiv.apply_symm_apply]
  rw [hp]
  exact hm.lintegral_comp (measurable_orderedPairingIntegrand R ρ hρ 1 1 (τ⁻¹ * σ))

/-- The single permutation sum in the cutoff moment formula. -/
noncomputable def permutationPairingCoefficient (n : ℕ) (R : ℝ)
    (ρ : ℝ × ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ π : Equiv.Perm (Fin n), ∫⁻ c, orderedPairingIntegrand R ρ 1 1 π c ∂
    (orderedChainMeasure (Ici 0) n).prod (orderedChainMeasure (Ici 0) n)

/-- Integrating the diagonal pairing gives the single permutation sum with
the exact n! multiplicity. This holds for extended nonnegative integrals. -/
theorem diagonalPairingCoefficient_eq_permutation (n : ℕ) {R : ℝ} (hR : 0 < R)
    (ρ : ℝ × ℝ → ℝ≥0∞) (hρ : Measurable ρ) :
    diagonalPairingCoefficient n R ρ =
      (n.factorial : ℝ≥0∞) * permutationPairingCoefficient n R ρ := by
  classical
  have hexpand (c : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ)) :
      diagonalPairingIntegrand R ρ c =
        ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
          orderedPairingIntegrand R ρ σ τ 1 c := by
    simp only [diagonalPairingIntegrand, diagonalChainKernel, orderedPairingIntegrand,
      Equiv.Perm.one_apply, ENNReal.ofReal_sum_of_nonneg
        (fun _ _ => orderedWaveKernel_nonneg hR _ _), Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
  have hmc (σ : Equiv.Perm (Fin n)) :
      Measurable (fun c => ∑ τ : Equiv.Perm (Fin n), orderedPairingIntegrand R ρ σ τ 1 c) :=
    Finset.measurable_sum _ fun τ _ => measurable_orderedPairingIntegrand R ρ hρ σ τ 1
  unfold diagonalPairingCoefficient permutationPairingCoefficient
  simp_rw [hexpand]
  rw [lintegral_finsetSum _ (fun σ _ => hmc σ)]
  simp_rw [lintegral_finsetSum _ (fun τ _ =>
    measurable_orderedPairingIntegrand R ρ hρ _ τ 1), orderedPairing_lintegral_reindex R ρ hρ]
  rw [Finset.sum_comm]
  let w (π : Equiv.Perm (Fin n)) : ℝ≥0∞ :=
    ∫⁻ c, orderedPairingIntegrand R ρ 1 1 π c ∂
      (orderedChainMeasure (Ici 0) n).prod (orderedChainMeasure (Ici 0) n)
  change (∑ τ : Equiv.Perm (Fin n), ∑ σ, w (τ⁻¹ * σ)) =
    (n.factorial : ℝ≥0∞) * ∑ π, w π
  have hsum (τ : Equiv.Perm (Fin n)) : (∑ σ : Equiv.Perm (Fin n), w (τ⁻¹ * σ)) = ∑ π, w π :=
    Fintype.sum_equiv (Equiv.mulLeft τ⁻¹) _ w (fun _ => rfl)
  simp_rw [hsum]
  simp [Fintype.card_perm, nsmul_eq_mul]

/-- The equivalent single-permutation form of the moment series. The
factorial cancels before summation, including for infinite coefficient mass. -/
theorem pairingMomentSeries_eq_permutation {R : ℝ} (hR : 0 < R)
    (ρ : ℝ × ℝ → ℝ≥0∞) (hρ : Measurable ρ) :
    pairingMomentSeries R ρ = 1 + ∑' k : ℕ, ENNReal.ofReal (R ^ (3 * (k+1))) *
      permutationPairingCoefficient (k+1) R ρ := by
  unfold pairingMomentSeries
  congr 1
  apply tsum_congr
  intro k
  rw [diagonalPairingCoefficient_eq_permutation _ hR ρ hρ, ← mul_assoc]
  congr 1
  have hn0 : 0 ≤ ((k+1).factorial : ℝ) := by positivity
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (div_nonneg (pow_nonneg hR.le _) hn0),
    div_mul_cancel₀ _ (by positivity)]

end SWEColored
