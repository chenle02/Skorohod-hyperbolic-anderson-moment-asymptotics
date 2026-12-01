module
public import SWEExactMomentsR6.CutoffClassTransfer
public import SWEExactMomentsR6.PhysicalThreshold
import Mathlib.Tactic
set_option autoImplicit false
@[expose] public section
open Set Filter Topology
namespace SWER6CutoffControls
open SWER6Limits SWER6CutoffTransfer

def zeroObjective (_ : Unit) : ℝ := 0
noncomputable def inverseRate (R : ℝ) : ℝ := 1 / R

theorem zeroObjective_sup : objectiveSup zeroObjective = 0 := by
  change sSup (Set.range (fun _ : Unit => (0 : ℝ))) = 0
  simp

theorem inverse_error_consumer :
    Tendsto inverseRate atTop (𝓝 (objectiveSup zeroObjective)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, 0 < R₀ ∧
        ∀ R : ℝ, R₀ ≤ R → ∀ p : ℝ, 2 ≤ p →
          |inverseRate R - objectiveSup zeroObjective| < ε := by
  have hi : Tendsto inverseRate atTop (𝓝 0) := by
    change Tendsto (fun R : ℝ => 1 / R) atTop (𝓝 (0 : ℝ))
    simpa only [one_div] using (tendsto_inv_atTop_zero :
      Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 (0 : ℝ)))
  have hrough : ∀ᶠ R in atTop, inverseRate R ≤ 1 := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    dsimp [inverseRate]
    exact (div_le_one (by linarith : (0 : ℝ) < R)).mpr hR
  have hcut : ∀ N : ℝ, 1 < N → ∀ η : ℝ, 0 < η →
      ∀ᶠ R in atTop, inverseRate R ≤ 0 + η := by
    intro N hN η hη
    exact (hi.eventually (eventually_lt_nhds (by simpa using hη))).mono fun _ h => h.le
  have htransfer : ∀ N : ℝ, 1 < N → ∀ R : ℝ, 0 < R →
      inverseRate R ≤ inverseRate R + inverseRate N := by
    intro N hN R hR
    exact le_add_of_nonneg_right (by dsimp [inverseRate]; positivity)
  have hlo : ∀ f : Unit, ∀ᶠ R in atTop, ∀ p : ℝ, 2 ≤ p → 0 ≤ inverseRate R := by
    intro f
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    intro p hp
    dsimp [inverseRate]
    positivity
  have h := cutoff_to_uniform_real_p zeroObjective (fun _ _ => 0)
    (fun R _ => inverseRate R) inverseRate (fun _ R => inverseRate R)
    (fun _ => 0) inverseRate 1 () rfl (fun _ => tendsto_const_nhds)
    hrough hi (by intro N hN; rw [zeroObjective_sup]) hcut htransfer
    (Eventually.of_forall (fun _ _ _ => le_rfl)) hlo
  exact ⟨h.2.2.1, h.2.2.2⟩

theorem nonvanishing_error_other_inputs :
    (∀ f : Unit, Tendsto (fun _ : ℝ => (0 : ℝ)) atTop (𝓝 (zeroObjective f))) ∧
    (∀ f : Unit, ∀ᶠ R : ℝ in atTop, (0 : ℝ) ≤ 1) ∧
    (∀ᶠ R : ℝ in atTop, (1 : ℝ) ≤ 1) ∧
    (∀ N : ℝ, 1 < N → (0 : ℝ) ≤ objectiveSup zeroObjective) ∧
    (∀ N : ℝ, 1 < N → ∀ η : ℝ, 0 < η → ∀ᶠ R : ℝ in atTop, (0 : ℝ) ≤ 0 + η) ∧
    (∀ N : ℝ, 1 < N → ∀ R : ℝ, 0 < R → (1 : ℝ) ≤ 0 + 1) := by
  refine ⟨fun _ => tendsto_const_nhds, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun _ => Eventually.of_forall (fun _ => by norm_num)
  · exact Eventually.of_forall (fun _ => le_rfl)
  · intro N hN
    rw [zeroObjective_sup]
  · exact fun _ _ η hη => Eventually.of_forall (fun _ => by linarith)
  · exact fun _ _ _ _ => by norm_num

theorem nonvanishing_error_not_zero :
    ¬ Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 0) := by
  intro h
  have h1 : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have he := tendsto_nhds_unique h h1
  norm_num at he

theorem missing_error_decay_limit_fails :
    ¬ Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 (objectiveSup zeroObjective)) := by
  rw [zeroObjective_sup]
  exact nonvanishing_error_not_zero

theorem missing_error_decay_uniform_fails :
    ¬ (∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, 0 < R₀ ∧
      ∀ R : ℝ, R₀ ≤ R → ∀ p : ℝ, 2 ≤ p →
        |(1 : ℝ) - objectiveSup zeroObjective| < ε) := by
  intro h
  obtain ⟨R₀, hR₀, hbad⟩ := h (1 / 2) (by norm_num)
  have hh := hbad R₀ le_rfl 2 le_rfl
  norm_num [zeroObjective_sup] at hh

end SWER6CutoffControls
