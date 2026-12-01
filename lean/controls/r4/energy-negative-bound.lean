module
public import SWEExactMomentsR4.Energy
public import Mathlib.Tactic.NormNum

set_option autoImplicit false
@[expose] public section
noncomputable section
open Set
open SWEExactMomentsR4.Energy
namespace EnergyControl

/-- R=2 and a nonzero velocity saturate the exact weighted Young rate. -/
theorem exact_rate :
    2 * (2 * 1 + 3) * inner ℝ (1 : ℝ) 4 ≤
      (2 * (2 * 1 + 3) / Real.sqrt (1 + 3)) * energy 2 1 3 (1 : ℝ) 4 0 1 :=
  energy_rate_exact 2 1 3 (1 : ℝ) 4 0 1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

theorem exact_values :
    energy 2 1 3 (1 : ℝ) 4 0 1 = 8 ∧
    2 * (2 * 1 + 3) * inner ℝ (1 : ℝ) 4 = 40 := by
  norm_num [energy, real_inner_eq_re_inner, RCLike.inner_apply]

/-- All potential pairings in this example are nonnegative. The same state
has old energy1, new energy4; factor1+3d/eta is sharp for the stated premises. -/
theorem switch_consumer :
    energy 1 1 1 (1 : ℝ) 0 1 0 ≤ (1 + 3 * 1 / 1) * energy 1 0 1 (1 : ℝ) 0 1 1 :=
  energy_switch_le 1 0 1 1 1 (1 : ℝ) 0 1 1 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def pathEnergy (s : ℝ) : ℝ :=
  energy 1 1 3 (Real.exp s) (Real.exp s) 0 ((Real.exp s) ^ 2)

theorem pathEnergy_eq (s : ℝ) : pathEnergy s = 5 * (Real.exp s) ^ 2 := by
  norm_num [pathEnergy, energy, Real.norm_eq_abs, sq_abs]

theorem path_identity (s : ℝ) : HasDerivAt pathEnergy
    (2 * (2 * 1 + 3) * inner ℝ (Real.exp s) (Real.exp s)) s := by
  rw [show pathEnergy = (fun t => 5 * (Real.exp t) ^ 2) from funext pathEnergy_eq]
  convert ((Real.hasDerivAt_exp s).mul (Real.hasDerivAt_exp s)).const_mul 5 using 1
  · funext t; dsimp; ring
  · simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]; ring

/-- Derive an actual block endpoint estimate from a nonconstant trajectory,
checking the energy derivative identity rather than postulating its growth. -/
theorem path_growth (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    pathEnergy t ≤ 5 * Real.exp (4 * t) := by
  have hc : Continuous pathEnergy := by
    rw [show pathEnergy = (fun t => 5 * (Real.exp t) ^ 2) from funext pathEnergy_eq]
    exact continuous_const.mul (Real.continuous_exp.pow 2)
  have h := energy_growth_on_block 1 1 3 0 1 Real.exp Real.exp (fun _ => (0 : ℝ))
    (fun s => (Real.exp s) ^ 2) (by norm_num) (by norm_num) (by norm_num)
    hc.continuousOn (fun s _ => path_identity s) (by intro s _; simp) t ht
  change pathEnergy t ≤ pathEnergy 0 * Real.exp ((2 * 1 * Real.sqrt (1 + 3)) * (t - 0)) at h
  have hzero : pathEnergy 0 = 5 := by norm_num [pathEnergy_eq]
  have hs : Real.sqrt (4 : ℝ) = 2 := by
    calc
      Real.sqrt (4 : ℝ) = Real.sqrt ((2 : ℝ) ^ 2) := by norm_num
      _ = 2 := Real.sqrt_sq (by norm_num)
  norm_num [hzero, hs] at h
  exact h

-- The earlier prose micro-contract omitted B>=0. These remaining scalar
-- premises hold at B=-2; the physical paper already has B>=0 from V>=0.
theorem negative_B_other_premises :
    (0 : ℝ) - ‖(0 : ℝ)‖ ^ 2 ≤ 0 * ‖(0 : ℝ)‖ ^ 2 ∧
    (0 : ℝ) ≤ (-2) * ‖(0 : ℝ)‖ ^ 2 ∧
    energy 1 0 1 (0 : ℝ) 1 0 0 = 1 := by
  norm_num [energy]

example : ‖(0 : ℝ)‖ ^ 2 ≤
    (1 + (-2 : ℝ) / 1) * energy 1 0 1 (0 : ℝ) 1 0 0 := by
  norm_num [energy]

end EnergyControl
