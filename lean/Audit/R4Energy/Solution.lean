import Mathlib
import SWEExactMomentsR4.Energy

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Finset Filter Metric Topology
open scoped ENNReal MeasureTheory BigOperators Topology
universe u_1

namespace SWECompanionAudit.SWEExactMomentsR4.Energy
variable {H : Type*} [NormedAddCommGroup H]
def energy (R lam eta : ℝ) (u velocity gradient : H) (P : ℝ) : ℝ :=
  ‖velocity‖ ^ 2 / R ^ 2 + ‖gradient‖ ^ 2 + (2 * lam + eta) * ‖u‖ ^ 2 - P
end SWECompanionAudit.SWEExactMomentsR4.Energy

/-- Original: SWEExactMomentsR4.Energy.energy_coercive; SWEExactMomentsR4/Energy.lean:20. -/
theorem SWECompanionAudit.SWEExactMomentsR4.Energy.energy_coercive :
  (∀ {H : Type u_1} [inst : NormedAddCommGroup H] (R lam eta : ℝ) (u velocity gradient : H) (P : ℝ),
          P - ‖gradient‖ ^ 2 ≤ lam * ‖u‖ ^ 2 →
            ‖velocity‖ ^ 2 / R ^ 2 + (lam + eta) * ‖u‖ ^ 2 ≤
              SWECompanionAudit.SWEExactMomentsR4.Energy.energy R lam eta u velocity gradient P) :=
  @_root_.SWEExactMomentsR4.Energy.energy_coercive

/-- Original: SWEExactMomentsR4.Energy.gradient_sq_le_energy; SWEExactMomentsR4/Energy.lean:28. -/
theorem SWECompanionAudit.SWEExactMomentsR4.Energy.gradient_sq_le_energy :
  (∀ {H : Type u_1} [inst : NormedAddCommGroup H] (R lam eta B : ℝ) (u velocity gradient : H) (P : ℝ),
          0 ≤ lam →
            0 < eta →
              0 ≤ B →
                P - ‖gradient‖ ^ 2 ≤ lam * ‖u‖ ^ 2 →
                  P ≤ B * ‖u‖ ^ 2 →
                    ‖gradient‖ ^ 2 ≤
                      (1 + B / eta) * SWECompanionAudit.SWEExactMomentsR4.Energy.energy R lam eta u velocity gradient P) :=
  @_root_.SWEExactMomentsR4.Energy.gradient_sq_le_energy

/-- Original: SWEExactMomentsR4.Energy.energy_rate_exact; SWEExactMomentsR4/Energy.lean:54. -/
theorem SWECompanionAudit.SWEExactMomentsR4.Energy.energy_rate_exact :
  (∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℝ H] (R lam eta : ℝ)
          (u velocity gradient : H) (P : ℝ),
          0 < R →
            0 ≤ lam →
              0 < eta →
                P - ‖gradient‖ ^ 2 ≤ lam * ‖u‖ ^ 2 →
                  2 * (2 * lam + eta) * Inner.inner ℝ u velocity ≤
                    R * (2 * lam + eta) / √(lam + eta) *
                      SWECompanionAudit.SWEExactMomentsR4.Energy.energy R lam eta u velocity gradient P) :=
  @_root_.SWEExactMomentsR4.Energy.energy_rate_exact

/-- Original: SWEExactMomentsR4.Energy.energy_rate; SWEExactMomentsR4/Energy.lean:88. -/
theorem SWECompanionAudit.SWEExactMomentsR4.Energy.energy_rate :
  (∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℝ H] (R lam eta : ℝ)
          (u velocity gradient : H) (P : ℝ),
          0 < R →
            0 ≤ lam →
              0 < eta →
                P - ‖gradient‖ ^ 2 ≤ lam * ‖u‖ ^ 2 →
                  2 * (2 * lam + eta) * Inner.inner ℝ u velocity ≤
                    2 * R * √(lam + eta) * SWECompanionAudit.SWEExactMomentsR4.Energy.energy R lam eta u velocity gradient P) :=
  @_root_.SWEExactMomentsR4.Energy.energy_rate

/-- Original: SWEExactMomentsR4.Energy.energy_switch_le; SWEExactMomentsR4/Energy.lean:110. -/
theorem SWECompanionAudit.SWEExactMomentsR4.Energy.energy_switch_le :
  (∀ {H : Type u_1} [inst : NormedAddCommGroup H] (R lamOld lamNew eta d : ℝ) (u velocity gradient : H)
          (POld PNew : ℝ),
          0 ≤ lamOld →
            0 < eta →
              0 ≤ d →
                POld - ‖gradient‖ ^ 2 ≤ lamOld * ‖u‖ ^ 2 →
                  |lamNew - lamOld| ≤ d →
                    |PNew - POld| ≤ d * ‖u‖ ^ 2 →
                      SWECompanionAudit.SWEExactMomentsR4.Energy.energy R lamNew eta u velocity gradient PNew ≤
                        (1 + 3 * d / eta) *
                          SWECompanionAudit.SWEExactMomentsR4.Energy.energy R lamOld eta u velocity gradient POld) :=
  @_root_.SWEExactMomentsR4.Energy.energy_switch_le

/-- Original: SWEExactMomentsR4.Energy.energy_growth_on_block; SWEExactMomentsR4/Energy.lean:141. -/
theorem SWECompanionAudit.SWEExactMomentsR4.Energy.energy_growth_on_block :
  (∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℝ H] (R lam eta a b : ℝ)
          (u velocity gradient : ℝ → H) (P : ℝ → ℝ),
          0 < R →
            0 ≤ lam →
              0 < eta →
                ContinuousOn (Y := ℝ)
                    (fun t =>
                      SWECompanionAudit.SWEExactMomentsR4.Energy.energy R lam eta (u t) (velocity t) (gradient t) (P t))
                    (Set.Icc a b) →
                  (∀ t ∈ Set.Ioo a b,
                      HasDerivAt
                        (fun s =>
                          SWECompanionAudit.SWEExactMomentsR4.Energy.energy R lam eta (u s) (velocity s) (gradient s) (P s))
                        (2 * (2 * lam + eta) * Inner.inner ℝ (u t) (velocity t)) t) →
                    (∀ t ∈ Set.Ioo a b, P t - ‖gradient t‖ ^ 2 ≤ lam * ‖u t‖ ^ 2) →
                      ∀ t ∈ Set.Icc a b,
                        SWECompanionAudit.SWEExactMomentsR4.Energy.energy R lam eta (u t) (velocity t) (gradient t) (P t) ≤
                          SWECompanionAudit.SWEExactMomentsR4.Energy.energy R lam eta (u a) (velocity a) (gradient a) (P a) *
                            Real.exp (2 * R * √(lam + eta) * (t - a))) :=
  @_root_.SWEExactMomentsR4.Energy.energy_growth_on_block
