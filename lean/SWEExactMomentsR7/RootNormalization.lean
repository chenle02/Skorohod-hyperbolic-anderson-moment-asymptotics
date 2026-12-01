module

public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Stirling

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Filter
open scoped Topology

namespace SWEExactMomentsR7Gamma

/-- Integer Stirling gives the normalized logarithmic factorial error. -/
theorem factorial_log_error_limit :
    Tendsto (fun n : ℕ =>
      (Real.log (Nat.factorial n) - (n : ℝ) * Real.log n + n) / n)
      atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hs : Tendsto (fun n : ℕ => Real.log (Stirling.stirlingSeq n) / n) atTop (𝓝 0) :=
    (Stirling.tendsto_stirlingSeq_sqrt_pi.log (Real.sqrt_pos.2 Real.pi_pos).ne').div_atTop hn
  have hl : Tendsto (fun n : ℕ => Real.log (n : ℝ) / n) atTop (𝓝 0) := by
    simpa only [Function.comp_def, pow_one, one_mul, add_zero] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hn
  have hc : Tendsto (fun n : ℕ => Real.log 2 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hn
  have ht := hs.add ((hc.add hl).const_mul (1 / 2 : ℝ))
  simp only [add_zero, mul_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn0
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
  rw [Stirling.log_stirlingSeq_formula, Real.log_mul (by norm_num) hnr,
    Real.log_div hnr (Real.exp_pos 1).ne', Real.log_exp]
  ring

/-- Monotonicity of the actual Gamma function supplies integer endpoint bounds. -/
theorem gamma_between_factorials {y : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hmy : (m : ℝ) ≤ y) (hym : y ≤ m + 1) :
    (Nat.factorial m : ℝ) ≤ Real.Gamma (y + 1) ∧
      Real.Gamma (y + 1) ≤ Nat.factorial (m + 1) := by
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hl := Real.Gamma_strictMonoOn_Ici.monotoneOn
    (show 2 ≤ (m : ℝ) + 1 by linarith)
    (show 2 ≤ y + 1 by linarith) (show (m : ℝ) + 1 ≤ y + 1 by linarith)
  have hu := Real.Gamma_strictMonoOn_Ici.monotoneOn
    (show 2 ≤ y + 1 by linarith)
    (show 2 ≤ ((m + 1 : ℕ) : ℝ) + 1 by push_cast; linarith)
    (show y + 1 ≤ ((m + 1 : ℕ) : ℝ) + 1 by push_cast; linarith)
  rw [Real.Gamma_nat_eq_factorial] at hl hu
  exact ⟨hl, hu⟩

/-- Transport integer Stirling along a rounded scale, with its rounding error explicit. -/
theorem scaled_factorial_log_limit {b : ℝ} (hb : 0 < b) (m : ℕ → ℕ)
    (hm : Tendsto m atTop atTop)
    (hr : Tendsto (fun n : ℕ => (m n : ℝ) / n) atTop (𝓝 b))
    (hd : Tendsto (fun n : ℕ => ((m n : ℝ) / n - b) * Real.log n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => Real.log (Nat.factorial (m n)) / n - b * Real.log n + b)
      atTop (𝓝 (b * Real.log b)) := by
  have he := (factorial_log_error_limit.comp hm).mul hr
  have ha := ((he.add (hr.mul (hr.log hb.ne'))).add hd).add
    ((tendsto_const_nhds : Tendsto (fun _ : ℕ => b) atTop (𝓝 b)).sub hr)
  simp only [zero_mul, zero_add, add_zero, sub_self] at ha
  apply ha.congr'
  filter_upwards [eventually_ne_atTop (0 : ℕ), hm.eventually (eventually_ne_atTop 0)] with n hn0 hm0
  have hnz : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
  have hmz : (m n : ℝ) ≠ 0 := by exact_mod_cast hm0
  dsimp
  rw [Real.log_div hmz hnz]
  field_simp
  <;> ring

/-- The logarithmic contribution of the floor error tends to zero. -/
theorem floor_log_drift_limit {b : ℝ} (hb : 0 < b) :
    Tendsto (fun n : ℕ => ((⌊b * (n : ℝ)⌋₊ : ℝ) / n - b) * Real.log n)
      atTop (𝓝 0) := by
  have hl : Tendsto (fun n : ℕ => -(Real.log (n : ℝ) / n)) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)).neg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hnp : (0 : ℝ) < n := by linarith
    have hlog := Real.log_nonneg hnr
    have hf := Nat.lt_floor_add_one (b * (n : ℝ))
    have hd : -(1 / (n : ℝ)) ≤ (⌊b * (n : ℝ)⌋₊ : ℝ) / n - b := by
      rw [le_sub_iff_add_le, le_div_iff₀ hnp]
      have hi : 1 / (n : ℝ) * n = 1 := div_mul_cancel₀ _ hnp.ne'
      nlinarith
    have hmul := mul_le_mul_of_nonneg_right hd hlog
    convert hmul using 1 <;> ring
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hnp : (0 : ℝ) < n := by linarith
    have hf := Nat.floor_le (show 0 ≤ b * (n : ℝ) by positivity)
    have hd : (⌊b * (n : ℝ)⌋₊ : ℝ) / n - b ≤ 0 := by
      rw [sub_nonpos, div_le_iff₀ hnp]
      exact hf
    exact mul_nonpos_of_nonpos_of_nonneg hd (Real.log_nonneg hnr)

/-- Real Gamma has the required scaled logarithmic rate, via integer bracketing. -/
theorem gamma_scaled_log_limit {b : ℝ} (hb : 0 < b) :
    Tendsto (fun n : ℕ => Real.log (Real.Gamma (b * n + 1)) / n - b * Real.log n + b)
      atTop (𝓝 (b * Real.log b)) := by
  let m : ℕ → ℕ := fun n => ⌊b * (n : ℝ)⌋₊
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hm : Tendsto m atTop atTop := tendsto_nat_floor_mul_atTop b hb
  have hr : Tendsto (fun n : ℕ => (m n : ℝ) / n) atTop (𝓝 b) :=
    (tendsto_nat_floor_mul_div_atTop hb.le).comp hn
  have hd := floor_log_drift_limit hb
  have hlow := scaled_factorial_log_limit hb m hm hr hd
  have hr1 : Tendsto (fun n : ℕ => ((m n + 1 : ℕ) : ℝ) / n) atTop (𝓝 b) := by
    have ht := hr.add (tendsto_const_nhds.div_atTop hn : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0))
    simpa only [Nat.cast_add, Nat.cast_one, add_div, add_zero] using ht
  have hl : Tendsto (fun n : ℕ => Real.log (n : ℝ) / n) atTop (𝓝 0) := by
    simpa only [Function.comp_def, pow_one, one_mul, add_zero] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hn
  have hd1 : Tendsto (fun n : ℕ => (((m n + 1 : ℕ) : ℝ) / n - b) * Real.log n)
      atTop (𝓝 0) := by
    have ht := hd.add hl
    simp only [add_zero] at ht
    convert ht using 1
    ext n
    push_cast
    dsimp [m]
    ring
  have hupp := scaled_factorial_log_limit hb (fun n => m n + 1)
    ((tendsto_add_atTop_nat 1).comp hm) hr1 hd1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hupp ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℕ), hm.eventually (eventually_ge_atTop 1)] with n hn1 hm1
    have hnp : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn1)
    have hg := gamma_between_factorials hm1
      (Nat.floor_le (show 0 ≤ b * (n : ℝ) by positivity))
      (Nat.lt_floor_add_one (b * (n : ℝ))).le
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < Nat.factorial (m n)) hg.1
    have ht := div_le_div_of_nonneg_right hlog hnp.le
    linarith
  · filter_upwards [eventually_ge_atTop (1 : ℕ), hm.eventually (eventually_ge_atTop 1)] with n hn1 hm1
    have hnp : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn1)
    have hg := gamma_between_factorials hm1
      (Nat.floor_le (show 0 ≤ b * (n : ℝ) by positivity))
      (Nat.lt_floor_add_one (b * (n : ℝ))).le
    have hlog := Real.log_le_log (Real.Gamma_pos_of_pos (show 0 < b * (n : ℝ) + 1 by positivity)) hg.2
    have ht := div_le_div_of_nonneg_right hlog hnp.le
    linarith

/-- Logarithmic form of the real-b Gamma/factorial normalization. -/
theorem gamma_factorial_log_limit {b : ℝ} (hb : 0 < b) :
    Tendsto (fun n : ℕ =>
      (Real.log (Real.Gamma (b * n + 1)) - b * Real.log (Nat.factorial n)) / n)
      atTop (𝓝 (b * Real.log b)) := by
  have ht := (gamma_scaled_log_limit hb).sub (factorial_log_error_limit.const_mul b)
  simp only [mul_zero, sub_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  field_simp
  <;> ring

/-- The real-b Gamma/factorial nth-root limit, with no ratio asymptotic assumed. -/
theorem gamma_factorial_root_limit {b : ℝ} (hb : 0 < b) :
    Tendsto (fun n : ℕ =>
      (Real.Gamma (b * n + 1) / (Nat.factorial n : ℝ) ^ b) ^ (1 / (n : ℝ)))
      atTop (𝓝 (b ^ b)) := by
  have ht := (Real.continuous_exp.tendsto (b * Real.log b)).comp (gamma_factorial_log_limit hb)
  rw [Real.rpow_def_of_pos hb, mul_comm (Real.log b) b] at ⊢
  apply ht.congr'
  filter_upwards with n
  dsimp only [Function.comp_def]
  have hg : 0 < Real.Gamma (b * (n : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hf : (0 : ℝ) < Nat.factorial n := by positivity
  rw [Real.rpow_def_of_pos (div_pos hg (Real.rpow_pos_of_pos hf b)),
    Real.log_div hg.ne' (Real.rpow_pos_of_pos hf b).ne', Real.log_rpow hf]
  congr 1
  ring

end SWEExactMomentsR7Gamma
