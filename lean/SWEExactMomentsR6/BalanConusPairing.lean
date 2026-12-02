module

public import SWEExactMomentsR6.BalanConusBox
public import SWEExactMomentsR6.IntegratedPairing
import Mathlib.Tactic

@[expose] public section
set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SWEColored

/-- Every cross pair has positive time and space differences, with time below
one and space below twice the half-width of the spatial window. -/
theorem balanConusChainBox_cross {n : ℕ} {R : ℝ}
    {ξ ζ : Fin n → ℝ × ℝ} (hξ : ξ ∈ balanConusChainBox n R false)
    (hζ : ζ ∈ balanConusChainBox n R true) (j k : Fin n) :
    0 < (ζ k).1 - (ξ j).1 ∧ (ζ k).1 - (ξ j).1 < 1 ∧
      0 < (ζ k).2 - (ξ j).2 ∧ (ζ k).2 - (ξ j).2 < 2 * (R / (32 * (n : ℝ))) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt j.isLt)
  obtain ⟨hs, hy⟩ := hξ j (mem_univ j)
  obtain ⟨hu, hz⟩ := hζ k (mem_univ k)
  have hleft := balanConusTimeWindow_bounds hs
  have hright := balanConusTimeWindow_bounds hu
  simp only [balanConusSpaceWindow, Bool.false_eq_true, ↓reduceIte, mem_Ioo] at hy hz hleft hright
  have hgap : (0 : ℝ) < 1 / (8 * (n : ℝ)) := by positivity
  exact ⟨by linarith [hleft.2, hright.1], by linarith [hleft.1, hright.2],
    by linarith [hy.2, hz.1], by linarith [hy.1, hz.2]⟩

/-- On these boxes every covariance factor has the same lower bound,
regardless of the matching. -/
theorem coloredCovariance_balanConusChainBox_le {n : ℕ} {R α β : ℝ}
    (hR : 0 < R) (hα : 0 < α) (hβ : 0 < β)
    {ξ ζ : Fin n → ℝ × ℝ} (hξ : ξ ∈ balanConusChainBox n R false)
    (hζ : ζ ∈ balanConusChainBox n R true) (j k : Fin n) :
    ENNReal.ofReal ((16 * (n : ℝ) / R) ^ α) ≤
      coloredCovariance α β ((ξ j).1 - (ζ k).1, (ξ j).2 - (ζ k).2) := by
  obtain ⟨ht, ht1, hx, hxd⟩ := balanConusChainBox_cross hξ hζ j k
  have htneg : (ξ j).1 - (ζ k).1 < 0 := by linarith
  have hxneg : (ξ j).2 - (ζ k).2 < 0 := by linarith
  have hstep : (ζ k).2 - (ξ j).2 ≤ R / (16 * (n : ℝ)) := by
    calc
      _ ≤ 2 * (R / (32 * (n : ℝ))) := hxd.le
      _ = _ := by ring
  have htime : 1 ≤ ((ζ k).1 - (ξ j).1) ^ (-β) := by
    have h := Real.rpow_le_rpow_of_nonpos ht ht1.le (neg_nonpos.mpr hβ.le)
    simpa only [Real.one_rpow] using h
  have hspace : (16 * (n : ℝ) / R) ^ α ≤ ((ζ k).2 - (ξ j).2) ^ (-α) := by
    have h := Real.rpow_le_rpow_of_nonpos hx hstep (neg_nonpos.mpr hα.le)
    simpa only [Real.rpow_neg_eq_inv_rpow (R / (16 * (n : ℝ))) α, inv_div] using h
  rw [coloredCovariance_eq_riesz hα hβ _ htneg.ne hxneg.ne]
  apply ENNReal.ofReal_le_ofReal
  change _ ≤ |(ξ j).1 - (ζ k).1| ^ (-β) * |(ξ j).2 - (ζ k).2| ^ (-α)
  rw [abs_of_neg htneg, abs_of_neg hxneg, neg_sub, neg_sub]
  calc
    _ = 1 * ((16 * (n : ℝ) / R) ^ α) := (one_mul _).symm
    _ ≤ _ := mul_le_mul htime hspace (Real.rpow_nonneg (by positivity) _) (le_trans zero_le_one htime)

/-- Restricting one matching integral to the pair box gives its explicit
wave, covariance, and volume lower bound. -/
theorem balanConus_orderedPairing_lintegral_lower {n : ℕ} (hn : 0 < n) {R α β : ℝ}
    (hR : 0 < R) (hα : 0 < α) (hβ : 0 < β) (π : Equiv.Perm (Fin n)) :
    ENNReal.ofReal (((1 / (2 * R)) ^ 2 * (16 * (n : ℝ) / R) ^ α *
        (R / (128 * (n : ℝ) ^ 2)) ^ 2) ^ n) ≤
      ∫⁻ chains, orderedPairingIntegrand R (coloredCovariance α β) 1 1 π chains ∂
        (orderedChainMeasure (Ici 0) n).prod (orderedChainMeasure (Ici 0) n) := by
  let μ := (orderedChainMeasure (Ici 0) n).prod (orderedChainMeasure (Ici 0) n)
  let box := balanConusChainBox n R false ×ˢ balanConusChainBox n R true
  let w : ℝ := 1 / (2 * R)
  let c : ℝ := (16 * (n : ℝ) / R) ^ α
  let v : ℝ := R / (128 * (n : ℝ) ^ 2)
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hbox : MeasurableSet box :=
    (measurableSet_balanConusChainBox n R false).prod (measurableSet_balanConusChainBox n R true)
  let weight := ENNReal.ofReal (w ^ n) * ENNReal.ofReal (w ^ n) * ENNReal.ofReal c ^ n
  change ENNReal.ofReal ((w ^ 2 * c * v ^ 2) ^ n) ≤ _
  calc
    _ = weight * μ box := by
      dsimp only [weight, μ, box]
      rw [orderedChainMeasure_pair_balanConusChainBox hn hR, ← ENNReal.ofReal_pow hc,
        ← ENNReal.ofReal_mul (pow_nonneg hw _),
        ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hw _) (pow_nonneg hw _)),
        ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (pow_nonneg hw _) (pow_nonneg hw _)) (pow_nonneg hc _))]
      congr 1
      simp only [mul_pow, pow_mul]
      rw [pow_two w, mul_pow]
    _ = ∫⁻ _ in box, weight ∂μ := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ chains in box, orderedPairingIntegrand R (coloredCovariance α β) 1 1 π chains ∂μ := by
      apply setLIntegral_mono' hbox
      intro chains hchains
      have hξ := orderedWaveKernel_balanConusChainBox hR hchains.1
      have hζ := orderedWaveKernel_balanConusChainBox hR hchains.2
      simp only [orderedPairingIntegrand, Equiv.Perm.one_apply, hξ, hζ]
      apply mul_le_mul' le_rfl
      calc
        _ = ∏ _j : Fin n, ENNReal.ofReal c := by simp
        _ ≤ _ := Finset.prod_le_prod fun j _ =>
          coloredCovariance_balanConusChainBox_le hR hα hβ hchains.1 hchains.2 j (π j)
    _ ≤ _ := setLIntegral_le_lintegral _ _

private theorem balanConus_degree_factor {R N α : ℝ} (hR : 0 < R) (hN : 0 < N) :
    R ^ (3 : ℕ) * ((1 / (2 * R)) ^ 2 * (16 * N / R) ^ α *
      (R / (128 * N ^ 2)) ^ 2) =
      16 ^ α / (4 * 128 ^ 2) * R ^ (3 - α) * N ^ (α - 4) := by
  have hRpow : R ^ (3 - α) = R ^ (3 : ℕ) / R ^ α := by
    rw [Real.rpow_sub hR]
    norm_num
  have hNpow : N ^ (α - 4) = N ^ α / N ^ (4 : ℕ) := by
    rw [Real.rpow_sub hN]
    norm_num
  rw [hRpow, hNpow, Real.div_rpow (by positivity) hR.le, Real.mul_rpow (by positivity) hN.le]
  field_simp [hR.ne', hN.ne', (Real.rpow_pos_of_pos hR α).ne']
  ring

/-- The degree-n lower bound for the full covariance, with the exact count
of all n! matchings. The degree in the series is indexed by n - 1. -/
theorem balanConus_pairingDegree_lower {n : ℕ} (hn : 0 < n) {R α β : ℝ}
    (hR : 0 < R) (hα : 0 < α) (hβ : 0 < β) :
    ENNReal.ofReal ((n.factorial : ℝ) *
      ((16 : ℝ) ^ α / (4 * 128 ^ 2) * R ^ (3 - α) * (n : ℝ) ^ (α - 4)) ^ n) ≤
      ENNReal.ofReal (R ^ (3 * n)) * permutationPairingCoefficient n R (coloredCovariance α β) := by
  let b : ℝ := (1 / (2 * R)) ^ 2 * (16 * (n : ℝ) / R) ^ α * (R / (128 * (n : ℝ) ^ 2)) ^ 2
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hsum : (n.factorial : ℝ≥0∞) * ENNReal.ofReal (b ^ n) ≤
      permutationPairingCoefficient n R (coloredCovariance α β) := by
    calc
      _ = ∑ _π : Equiv.Perm (Fin n), ENNReal.ofReal (b ^ n) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun π _ =>
        balanConus_orderedPairing_lintegral_lower hn hR hα hβ π
  refine Eq.trans_le ?_ (mul_le_mul' le_rfl hsum)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (pow_nonneg hR.le _)]
  congr 1
  rw [← balanConus_degree_factor hR hn', mul_pow, pow_mul]
  ring

end SWEColored
