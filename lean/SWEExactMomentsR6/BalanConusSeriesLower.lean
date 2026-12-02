module

public import SWEExactMomentsR6.BalanConusPairing
import SWEExactMomentsR6.RoughPairingAssembly
import Mathlib.Tactic

@[expose] public section
set_option autoImplicit false

open scoped ENNReal

namespace SWEColored

/-- The constant in the factorial-adjusted degree-n lower bound. -/
noncomputable def balanConusSeriesConstant (α : ℝ) : ℝ :=
  16 ^ α / (4 * 128 ^ 2 * Real.exp 1)

private theorem balanConus_factorial_lower (n : ℕ) :
    ((n : ℝ) / Real.exp 1) ^ n ≤ (n.factorial : ℝ) := by
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have h := (div_le_iff₀ hfac).mp (Real.pow_div_factorial_le_exp (n : ℝ) (Nat.cast_nonneg n) n)
  rw [div_pow, div_le_iff₀ (pow_pos (Real.exp_pos _) _), ← Real.exp_nat_mul, mul_one,
    mul_comm (n.factorial : ℝ)]
  exact h

/-- The real-number comparison of the factorial-adjusted degree-n lower bound with the degree-n lower bound. -/
theorem balanConus_pairingDegree_real_comparison {n : ℕ} (hn : 0 < n) {R α : ℝ}
    (hR : 0 < R) :
    (balanConusSeriesConstant α * (R / (n : ℝ)) ^ (3 - α)) ^ n ≤
      (n.factorial : ℝ) *
        ((16 : ℝ) ^ α / (4 * 128 ^ 2) * R ^ (3 - α) * (n : ℝ) ^ (α - 4)) ^ n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hnPow : (n : ℝ) * (n : ℝ) ^ (α - 4) = (n : ℝ) ^ (α - 3) := by
    calc
      _ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (α - 4) := by rw [Real.rpow_one]
      _ = (n : ℝ) ^ (1 + (α - 4)) := (Real.rpow_add hn' _ _).symm
      _ = _ := by
        congr 1
        ring
  have hratio : (R / (n : ℝ)) ^ (3 - α) =
      R ^ (3 - α) * ((n : ℝ) * (n : ℝ) ^ (α - 4)) := by
    rw [Real.div_rpow hR.le hn'.le, div_eq_mul_inv, ← Real.rpow_neg hn'.le, hnPow]
    congr 2
    ring
  let a : ℝ := 16 ^ α / (4 * 128 ^ 2) * R ^ (3 - α) * (n : ℝ) ^ (α - 4)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  calc
    _ = (((n : ℝ) / Real.exp 1) * a) ^ n := by
      congr 1
      rw [hratio]
      dsimp [balanConusSeriesConstant, a]
      ring
    _ = ((n : ℝ) / Real.exp 1) ^ n * a ^ n := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right (balanConus_factorial_lower n) (pow_nonneg ha _)

/-- The factorial-adjusted degree-n lower bound for the actual degree-n coefficient. -/
theorem balanConus_pairingDegree_pow_lower {n : ℕ} (hn : 0 < n) {R α β : ℝ}
    (hR : 0 < R) (hα : 0 < α) (hβ : 0 < β) :
    ENNReal.ofReal ((balanConusSeriesConstant α * (R / (n : ℝ)) ^ (3 - α)) ^ n) ≤
      ENNReal.ofReal (R ^ (3 * n)) * permutationPairingCoefficient n R (coloredCovariance α β) :=
  (ENNReal.ofReal_le_ofReal (balanConus_pairingDegree_real_comparison hn hR)).trans
    (balanConus_pairingDegree_lower hn hR hα hβ)

/-- The term of positive degree n occurs at index n-1 in the nonnegative
single-permutation expansion of the full moment series. -/
theorem balanConus_pairingDegree_le_series {n : ℕ} (hn : 0 < n) {R α β : ℝ}
    (hR : 0 < R) :
    ENNReal.ofReal (R ^ (3 * n)) * permutationPairingCoefficient n R (coloredCovariance α β) ≤
      pairingMomentSeries R (coloredCovariance α β) := by
  rw [pairingMomentSeries_eq_permutation hR _ (measurable_coloredCovariance α β)]
  let term (k : ℕ) := ENNReal.ofReal (R ^ (3 * (k + 1))) *
    permutationPairingCoefficient (k + 1) R (coloredCovariance α β)
  have hindex : n - 1 + 1 = n := by omega
  have hterm : term (n - 1) =
      ENNReal.ofReal (R ^ (3 * n)) * permutationPairingCoefficient n R (coloredCovariance α β) := by
    dsimp only [term]
    rw [hindex]
  change _ ≤ 1 + ∑' k, term k
  rw [← hterm]
  simpa only [zero_add] using add_le_add (show (0 : ℝ≥0∞) ≤ 1 from zero_le)
    (ENNReal.le_tsum (f := term) (n - 1))

/-- The factorial-adjusted degree-n lower bound in real numbers. The proved rough upper
bound ensures that the degree term is finite before taking its real value. -/
theorem balanConus_pairingDegree_toReal_lower {n : ℕ} (hn : 0 < n) {R α β : ℝ}
    (hR : 0 < R) (hα : 0 < α) (hα₁ : α < 1) (hβ : 0 < β) (hβ₁ : β < 1) :
    (balanConusSeriesConstant α * (R / (n : ℝ)) ^ (3 - α)) ^ n ≤
      (ENNReal.ofReal (R ^ (3 * n)) *
        permutationPairingCoefficient n R (coloredCovariance α β)).toReal := by
  obtain ⟨C, K, _, _, hbound⟩ := pairingMomentSeries_full_rough hα hα₁ hβ hβ₁ roughMomentBound
  have hseries : pairingMomentSeries R (coloredCovariance α β) < ∞ :=
    (hbound R hR).trans_lt ENNReal.ofReal_lt_top
  have hdegree := (balanConus_pairingDegree_le_series (α := α) (β := β) hn hR).trans_lt hseries
  exact (ENNReal.ofReal_le_iff_le_toReal hdegree.ne).mp
    (balanConus_pairingDegree_pow_lower hn hR hα hβ)

/-- The full pairing series has an exponential lower bound for every
positive radius, with the rate chosen independently of the radius. -/
theorem balanConus_pairingMomentSeries_exp_lower {α β : ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (hβ : 0 < β) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ R : ℝ, 0 < R →
      ENNReal.ofReal ((1 / 2) * Real.exp (γ * R)) ≤
        pairingMomentSeries R (coloredCovariance α β) := by
  let κ := 3 - α
  let b := balanConusSeriesConstant α
  let η := (b / 2) ^ κ⁻¹
  let R₀ := 2 / η
  let γ := η * Real.log 2 / 2
  have hκ : 0 < κ := by dsimp [κ]; linarith
  have hb : 0 < b := by dsimp [b, balanConusSeriesConstant]; positivity
  have hη : 0 < η := Real.rpow_pos_of_pos (by positivity) _
  have hηpow : η ^ κ = b / 2 := Real.rpow_inv_rpow (by positivity) hκ.ne'
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hγ : 0 < γ := by dsimp [γ]; positivity
  refine ⟨γ, hγ, fun R hR => ?_⟩
  by_cases hlarge : R₀ ≤ R
  · let n : ℕ := ⌊η * R⌋₊
    have hmesh : 2 ≤ η * R := by
      have h := (div_le_iff₀ hη).mp hlarge
      linarith
    have hlo : η * R / 2 ≤ (n : ℝ) := by
      have h : η * R < (n : ℝ) + 1 := Nat.lt_floor_add_one _
      linarith
    have hhi : (n : ℝ) ≤ η * R := Nat.floor_le (by positivity)
    have hn' : (0 : ℝ) < n := by linarith
    have hn : 0 < n := by exact_mod_cast hn'
    have hratio : 1 / η ≤ R / (n : ℝ) := by
      apply (le_div_iff₀ hn').2
      rw [one_div_mul_eq_div]
      apply (div_le_iff₀ hη).2
      linarith
    have hbase : 2 ≤ b * (R / (n : ℝ)) ^ κ := by
      calc
        _ = b * (1 / η) ^ κ := by
          rw [one_div, Real.inv_rpow hη.le, hηpow]
          field_simp [hb.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) hratio hκ.le) hb.le
    have hexp : Real.exp (γ * R) ≤ (2 : ℝ) ^ n := by
      calc
        _ ≤ Real.exp ((n : ℝ) * Real.log 2) := by
          apply Real.exp_le_exp.mpr
          calc
            γ * R = η * R / 2 * Real.log 2 := by dsimp [γ]; ring
            _ ≤ _ := mul_le_mul_of_nonneg_right hlo hlog.le
        _ = _ := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num : 0 < (2 : ℝ))]
    calc
      _ ≤ ENNReal.ofReal ((b * (R / (n : ℝ)) ^ κ) ^ n) := by
        apply ENNReal.ofReal_le_ofReal
        have hhalf : 1 / 2 * Real.exp (γ * R) ≤ Real.exp (γ * R) := by
          linarith [Real.exp_pos (γ * R)]
        exact hhalf.trans (hexp.trans (pow_le_pow_left₀ (by norm_num) hbase n))
      _ ≤ _ := (balanConus_pairingDegree_pow_lower hn hR hα hβ).trans
        (balanConus_pairingDegree_le_series hn hR)
  · have hthreshold : γ * R₀ = Real.log 2 := by
      dsimp [γ, R₀]
      field_simp [hη.ne']
    have hrate : γ * R ≤ Real.log 2 := by
      rw [← hthreshold]
      exact mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge hlarge)) hγ.le
    have hsmall := Real.exp_le_exp.mpr hrate
    rw [Real.exp_log (by norm_num : 0 < (2 : ℝ))] at hsmall
    have hreal : 1 / 2 * Real.exp (γ * R) ≤ 1 := by linarith
    exact (ENNReal.ofReal_le_ofReal hreal).trans (by
      rw [ENNReal.ofReal_one]
      exact one_le_pairingMomentSeries _ _)

end SWEColored
