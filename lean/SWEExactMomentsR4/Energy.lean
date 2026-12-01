module
public import SWEExactMomentsR4.ScalarODE
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
@[expose] public section
noncomputable section
open Set
namespace SWEExactMomentsR4.Energy

variable {H : Type*} [NormedAddCommGroup H]

/-- The continued displacement, velocity and spatial gradient enter the same
energy. P is the actual potential pairing supplied by the analytic application. -/
def energy (R lam eta : ℝ) (u velocity gradient : H) (P : ℝ) : ℝ :=
  ‖velocity‖ ^ 2 / R ^ 2 + ‖gradient‖ ^ 2 + (2 * lam + eta) * ‖u‖ ^ 2 - P

/-- Coercivity follows from the Rayleigh form inequality. -/
theorem energy_coercive (R lam eta : ℝ) (u velocity gradient : H) (P : ℝ)
    (hRayleigh : P - ‖gradient‖ ^ 2 ≤ lam * ‖u‖ ^ 2) :
    ‖velocity‖ ^ 2 / R ^ 2 + (lam + eta) * ‖u‖ ^ 2 ≤
      energy R lam eta u velocity gradient P := by
  dsimp [energy]
  linarith

/-- The same energy controls the spatial gradient with the stated factor. -/
theorem gradient_sq_le_energy (R lam eta B : ℝ) (u velocity gradient : H) (P : ℝ)
    (hlam : 0 ≤ lam) (heta : 0 < eta) (hB : 0 ≤ B)
    (hRayleigh : P - ‖gradient‖ ^ 2 ≤ lam * ‖u‖ ^ 2)
    (hPotential : P ≤ B * ‖u‖ ^ 2) :
    ‖gradient‖ ^ 2 ≤ (1 + B / eta) * energy R lam eta u velocity gradient P := by
  have hv : 0 ≤ ‖velocity‖ ^ 2 / R ^ 2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hc := energy_coercive R lam eta u velocity gradient P hRayleigh
  have hn : eta * ‖u‖ ^ 2 ≤ energy R lam eta u velocity gradient P := by
    nlinarith [mul_nonneg hlam (sq_nonneg ‖u‖)]
  have hn' : ‖u‖ ^ 2 ≤ energy R lam eta u velocity gradient P / eta := by
    apply (le_div_iff₀ heta).2
    nlinarith
  have hg : ‖gradient‖ ^ 2 ≤ energy R lam eta u velocity gradient P + B * ‖u‖ ^ 2 := by
    dsimp [energy]
    nlinarith [mul_nonneg hlam (sq_nonneg ‖u‖), mul_nonneg heta.le (sq_nonneg ‖u‖)]
  calc
    ‖gradient‖ ^ 2 ≤ energy R lam eta u velocity gradient P + B * ‖u‖ ^ 2 := hg
    _ ≤ energy R lam eta u velocity gradient P + B *
        (energy R lam eta u velocity gradient P / eta) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hn' hB)
    _ = (1 + B / eta) * energy R lam eta u velocity gradient P := by ring

variable [InnerProductSpace ℝ H]

/-- Exact weighted Cauchy/Young energy rate. This uses the real Hilbert inner
product rather than assuming the desired scalar growth coefficient. -/
theorem energy_rate_exact (R lam eta : ℝ) (u velocity gradient : H) (P : ℝ)
    (hR : 0 < R) (hlam : 0 ≤ lam) (heta : 0 < eta)
    (hRayleigh : P - ‖gradient‖ ^ 2 ≤ lam * ‖u‖ ^ 2) :
    2 * (2 * lam + eta) * inner ℝ u velocity ≤
      (R * (2 * lam + eta) / Real.sqrt (lam + eta)) *
        energy R lam eta u velocity gradient P := by
  have hspos : 0 < Real.sqrt (lam + eta) := Real.sqrt_pos.2 (by linarith)
  have hs : Real.sqrt (lam + eta) ^ 2 = lam + eta := Real.sq_sqrt (by linarith)
  have hc := energy_coercive R lam eta u velocity gradient P hRayleigh
  have hy : 2 * Real.sqrt (lam + eta) * ‖u‖ * (‖velocity‖ / R) ≤
      energy R lam eta u velocity gradient P := by
    have hsq := sq_nonneg (‖velocity‖ / R - Real.sqrt (lam + eta) * ‖u‖)
    rw [sub_sq, mul_pow, div_pow, hs] at hsq
    nlinarith
  have hyR := mul_le_mul_of_nonneg_left hy hR.le
  have hcancel : R * (2 * Real.sqrt (lam + eta) * ‖u‖ * (‖velocity‖ / R)) =
      2 * Real.sqrt (lam + eta) * (‖u‖ * ‖velocity‖) := by
    field_simp
  rw [hcancel] at hyR
  have hi : 2 * Real.sqrt (lam + eta) * inner ℝ u velocity ≤
      R * energy R lam eta u velocity gradient P :=
    (mul_le_mul_of_nonneg_left (real_inner_le_norm u velocity)
      (mul_nonneg (by norm_num) hspos.le)).trans hyR
  have hcoef : 0 ≤ (2 * lam + eta) / Real.sqrt (lam + eta) :=
    div_nonneg (by linarith) hspos.le
  have hh := mul_le_mul_of_nonneg_left hi hcoef
  have hleft : ((2 * lam + eta) / Real.sqrt (lam + eta)) *
      (2 * Real.sqrt (lam + eta) * inner ℝ u velocity) =
      2 * (2 * lam + eta) * inner ℝ u velocity := by
    field_simp
  rw [hleft] at hh
  convert hh using 1; ring

/-- The exact rate implies the uniform spectral rate used on each block. -/
theorem energy_rate (R lam eta : ℝ) (u velocity gradient : H) (P : ℝ)
    (hR : 0 < R) (hlam : 0 ≤ lam) (heta : 0 < eta)
    (hRayleigh : P - ‖gradient‖ ^ 2 ≤ lam * ‖u‖ ^ 2) :
    2 * (2 * lam + eta) * inner ℝ u velocity ≤
      (2 * R * Real.sqrt (lam + eta)) * energy R lam eta u velocity gradient P := by
  have hc := energy_coercive R lam eta u velocity gradient P hRayleigh
  have hE : 0 ≤ energy R lam eta u velocity gradient P :=
    (add_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))
      (mul_nonneg (by linarith) (sq_nonneg _))).trans hc
  have hspos : 0 < Real.sqrt (lam + eta) := Real.sqrt_pos.2 (by linarith)
  have hs : Real.sqrt (lam + eta) ^ 2 = lam + eta := Real.sq_sqrt (by linarith)
  have hcoef : R * (2 * lam + eta) / Real.sqrt (lam + eta) ≤
      2 * R * Real.sqrt (lam + eta) := by
    apply (div_le_iff₀ hspos).2
    have hsR := congrArg (fun x : ℝ => R * x) hs
    nlinarith [mul_nonneg hR.le heta.le]
  exact (energy_rate_exact R lam eta u velocity gradient P hR hlam heta hRayleigh).trans
    (mul_le_mul_of_nonneg_right hcoef hE)

omit [InnerProductSpace ℝ H] in
/-- Switching the potential evaluates both energies on the same continued
state. The factor three follows from the two spectral terms and potential term. -/
theorem energy_switch_le (R lamOld lamNew eta d : ℝ)
    (u velocity gradient : H) (POld PNew : ℝ)
    (hlam : 0 ≤ lamOld) (heta : 0 < eta) (hd : 0 ≤ d)
    (hRayleigh : POld - ‖gradient‖ ^ 2 ≤ lamOld * ‖u‖ ^ 2)
    (hLambda : |lamNew - lamOld| ≤ d)
    (hPotential : |PNew - POld| ≤ d * ‖u‖ ^ 2) :
    energy R lamNew eta u velocity gradient PNew ≤
      (1 + 3 * d / eta) * energy R lamOld eta u velocity gradient POld := by
  have hc := energy_coercive R lamOld eta u velocity gradient POld hRayleigh
  have hv : 0 ≤ ‖velocity‖ ^ 2 / R ^ 2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hn : eta * ‖u‖ ^ 2 ≤ energy R lamOld eta u velocity gradient POld := by
    nlinarith [mul_nonneg hlam (sq_nonneg ‖u‖)]
  have hn' : ‖u‖ ^ 2 ≤ energy R lamOld eta u velocity gradient POld / eta := by
    apply (le_div_iff₀ heta).2
    nlinarith
  have hdiff : energy R lamNew eta u velocity gradient PNew ≤
      energy R lamOld eta u velocity gradient POld + 3 * d * ‖u‖ ^ 2 := by
    have hL := mul_le_mul_of_nonneg_right (abs_le.mp hLambda).2 (sq_nonneg ‖u‖)
    have hP := (abs_le.mp hPotential).1
    dsimp [energy]
    nlinarith
  calc
    energy R lamNew eta u velocity gradient PNew ≤
        energy R lamOld eta u velocity gradient POld + 3 * d * ‖u‖ ^ 2 := hdiff
    _ ≤ energy R lamOld eta u velocity gradient POld + 3 * d *
        (energy R lamOld eta u velocity gradient POld / eta) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hn' (mul_nonneg (by norm_num) hd))
    _ = (1 + 3 * d / eta) * energy R lamOld eta u velocity gradient POld := by ring

/-- Actual energy growth on a time block, derived from the named PDE energy
identity and Rayleigh inequality rather than an assumed endpoint estimate. -/
theorem energy_growth_on_block
    (R lam eta a b : ℝ) (u velocity gradient : ℝ → H) (P : ℝ → ℝ)
    (hR : 0 < R) (hlam : 0 ≤ lam) (heta : 0 < eta)
    (hContinuous : ContinuousOn (fun t => energy R lam eta (u t) (velocity t) (gradient t) (P t))
      (Icc a b))
    (hIdentity : ∀ t ∈ Ioo a b,
      HasDerivAt (fun s => energy R lam eta (u s) (velocity s) (gradient s) (P s))
        (2 * (2 * lam + eta) * inner ℝ (u t) (velocity t)) t)
    (hRayleigh : ∀ t ∈ Ioo a b, P t - ‖gradient t‖ ^ 2 ≤ lam * ‖u t‖ ^ 2) :
    ∀ t ∈ Icc a b,
      energy R lam eta (u t) (velocity t) (gradient t) (P t) ≤
        energy R lam eta (u a) (velocity a) (gradient a) (P a) *
          Real.exp ((2 * R * Real.sqrt (lam + eta)) * (t - a)) := by
  apply ScalarODE.exp_upper_of_deriv_le hContinuous hIdentity
  intro t ht
  exact energy_rate R lam eta (u t) (velocity t) (gradient t) (P t)
    hR hlam heta (hRayleigh t ht)

end SWEExactMomentsR4.Energy
