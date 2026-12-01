module

import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.Analysis.SpecificLimits.Normed

public section

set_option autoImplicit false
open Filter MeasureTheory
open scoped Topology BigOperators
namespace SWEExactMomentsR8.Series

 theorem factorial_le_gamma {κ : ℝ} (hκ : 1 ≤ κ) (n : ℕ) :
    (n.factorial : ℝ) ≤ Real.Gamma (κ * n + 1) := by
  by_cases hn : n = 0
  · subst n; simp
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have harg : (n : ℝ) + 1 ≤ κ * n + 1 := by nlinarith
  rw [← Real.Gamma_nat_eq_factorial]
  exact Real.Gamma_strictMonoOn_Ici.monotoneOn
    (show (2 : ℝ) ≤ (n : ℝ) + 1 by linarith)
    (show (2 : ℝ) ≤ κ * n + 1 by linarith) harg

 theorem gamma_envelope_summable {B κ : ℝ} (hB : 0 ≤ B) (hκ : 1 ≤ κ) :
    Summable (fun n : ℕ => B ^ n / Real.Gamma (κ * n + 1)) := by
  apply (Real.summable_pow_div_factorial B).of_norm_bounded
  intro n
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hg := factorial_le_gamma hκ n
  rw [Real.norm_of_nonneg (div_nonneg (pow_nonneg hB _) (le_trans hf.le hg))]
  exact div_le_div_of_nonneg_left (pow_nonneg hB _) hf hg

end SWEExactMomentsR8.Series
