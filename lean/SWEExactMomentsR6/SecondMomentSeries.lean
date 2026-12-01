module

public import SWEExactMomentsR6.OrderedWaveMass
public import SWEExactMomentsR6.ColoredCovariance
import Mathlib.Tactic

@[expose] public section
set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SWEColored

open SWER6Amplitude

/-- The diagonal pairing kernel C_{n,R} is the sum of the ordered kernels
over permutations of the chain points, at the observation (1,0). -/
noncomputable def diagonalChainKernel {n : ℕ} (R : ℝ) (points : Fin n → ℝ × ℝ) : ℝ :=
  ∑ σ : Equiv.Perm (Fin n), orderedWaveKernel R (fun j => points (σ j)) (1, 0)

/-- The averaged symmetrization of the ordered kernel at (1,0). -/
noncomputable def symmetrizedEndpointKernel {n : ℕ} (R : ℝ) (points : Fin n → ℝ × ℝ) : ℝ :=
  diagonalChainKernel R points / (n.factorial : ℝ)

/-- The diagonal pairing kernel equals n! times the symmetrized kernel. -/
theorem diagonalChainKernel_eq_factorial_mul {n : ℕ} (R : ℝ) (points : Fin n → ℝ × ℝ) :
    diagonalChainKernel R points = (n.factorial : ℝ) * symmetrizedEndpointKernel R points := by
  unfold symmetrizedEndpointKernel
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp

theorem diagonalChainKernel_nonneg {n : ℕ} {R : ℝ} (hR : 0 < R)
    (points : Fin n → ℝ × ℝ) : 0 ≤ diagonalChainKernel R points :=
  Finset.sum_nonneg fun _ _ => orderedWaveKernel_nonneg hR _ _

theorem measurable_diagonalChainKernel (n : ℕ) (R : ℝ) :
    Measurable (diagonalChainKernel (n := n) R) := by
  unfold diagonalChainKernel
  refine Finset.measurable_sum _ fun σ _ => ?_
  have hperm : Measurable (fun p : Fin n → ℝ × ℝ => fun j : Fin n => p (σ j)) :=
    measurable_pi_iff.2 (fun j => measurable_pi_apply (σ j))
  exact (measurable_orderedWaveKernel n R).comp (hperm.prodMk measurable_const)

/-- The nonnegative integrand pairing two symmetrized chains coordinatewise. -/
noncomputable def diagonalPairingIntegrand {n : ℕ} (R : ℝ) (ρ : ℝ × ℝ → ℝ≥0∞)
    (chains : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ)) : ℝ≥0∞ :=
  ENNReal.ofReal (diagonalChainKernel R chains.1) *
    ENNReal.ofReal (diagonalChainKernel R chains.2) *
      ∏ j : Fin n, ρ (((chains.1 j).1 - (chains.2 j).1), ((chains.1 j).2 - (chains.2 j).2))

/-- Measurable covariance gives a measurable diagonal pairing integrand. -/
theorem measurable_diagonalPairingIntegrand (n : ℕ) (R : ℝ) (ρ : ℝ × ℝ → ℝ≥0∞)
    (hρ : Measurable ρ) : Measurable (diagonalPairingIntegrand (n := n) R ρ) := by
  have hc := measurable_diagonalChainKernel n R
  have hd (j : Fin n) :
      Measurable (fun z : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ) =>
        (((z.1 j).1 - (z.2 j).1), ((z.1 j).2 - (z.2 j).2))) := by
    have hleft := (measurable_pi_apply j).comp
      (measurable_fst : Measurable (Prod.fst : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ) →
        Fin n → ℝ × ℝ))
    have hright := (measurable_pi_apply j).comp
      (measurable_snd : Measurable (Prod.snd : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ) →
        Fin n → ℝ × ℝ))
    exact (hleft.fst.sub hright.fst).prodMk (hleft.snd.sub hright.snd)
  unfold diagonalPairingIntegrand
  exact (((hc.comp measurable_fst).ennreal_ofReal).mul
    ((hc.comp measurable_snd).ennreal_ofReal)).mul
      (Finset.measurable_prod _ fun j _ => hρ.comp (hd j))

/-- The diagonal pairing integrated over both nonnegative-time chains. -/
noncomputable def diagonalPairingCoefficient (n : ℕ) (R : ℝ)
    (ρ : ℝ × ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ chains, diagonalPairingIntegrand R ρ chains ∂
    (orderedChainMeasure (Ici 0) n).prod (orderedChainMeasure (Ici 0) n)

/-- The paper's series M_R(ρ) in extended nonnegative reals. -/
noncomputable def pairingMomentSeries (R : ℝ) (ρ : ℝ × ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  1 + ∑' k : ℕ, ENNReal.ofReal (R ^ (3 * (k+1)) / ((k+1).factorial : ℝ)) *
    diagonalPairingCoefficient (k+1) R ρ

theorem one_le_pairingMomentSeries (R : ℝ) (ρ : ℝ × ℝ → ℝ≥0∞) :
    1 ≤ pairingMomentSeries R ρ := by
  unfold pairingMomentSeries
  exact le_self_add

/-- The actual series is monotone in the covariance, whether finite or infinite. -/
theorem pairingMomentSeries_mono (R : ℝ) {ρ σ : ℝ × ℝ → ℝ≥0∞} (h : ∀ q, ρ q ≤ σ q) :
    pairingMomentSeries R ρ ≤ pairingMomentSeries R σ := by
  unfold pairingMomentSeries
  apply add_le_add le_rfl
  apply ENNReal.tsum_le_tsum
  intro k
  apply mul_le_mul' le_rfl
  apply lintegral_mono
  intro chains
  unfold diagonalPairingIntegrand
  apply mul_le_mul' le_rfl
  exact Finset.prod_le_prod' fun j _ => h _

end SWEColored
