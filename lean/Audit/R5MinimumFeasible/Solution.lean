import Mathlib
import SWEExactMomentsR5.MinimumFeasible

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Finset Filter Metric Topology
open scoped ENNReal MeasureTheory BigOperators Topology
universe u_1 u_2

/-- Original: SWERadius.minimum_feasible; SWEExactMomentsR5/MinimumFeasible.lean:11. -/
theorem SWECompanionAudit.SWERadius.minimum_feasible :
  (∀ {H : Type u_1} {B : Type u_2} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℝ H]
          [CompleteSpace H] [inst_3 : NormedAddCommGroup B] [inst_4 : NormedSpace ℝ B] (T : H →L[ℝ] B)
          (z : B) (eps : ℝ),
          (∃ f, ‖HSub.hSub (β := B) z (T f : B)‖ ≤ eps) →
            ∃ f,
              ‖HSub.hSub (β := B) z (T f : B)‖ ≤ eps ∧
                ∀ (g : H), ‖HSub.hSub (β := B) z (T g : B)‖ ≤ eps → ‖f‖ ≤ ‖g‖) :=
  @_root_.SWERadius.minimum_feasible
