module
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Analysis.Normed.Module.Convex

@[expose] public section
set_option autoImplicit false
open Set
namespace SWERadius
variable {H B : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [NormedAddCommGroup B] [NormedSpace ℝ B]
theorem minimum_feasible (T : H →L[ℝ] B) (z : B) (eps : ℝ)
    (hne : ∃ f : H, ‖z - T f‖ ≤ eps) :
    ∃ f : H, ‖z - T f‖ ≤ eps ∧ ∀ g : H, ‖z - T g‖ ≤ eps → ‖f‖ ≤ ‖g‖ := by
  let K : Set H := T ⁻¹' Metric.closedBall z eps
  have hk : ∀ f : H, f ∈ K ↔ ‖z - T f‖ ≤ eps := by
    intro f
    simp only [K, mem_preimage, Metric.mem_closedBall, dist_eq_norm]
    rw [norm_sub_rev]
  have hc : IsClosed K := Metric.isClosed_closedBall.preimage T.continuous
  have hv : Convex ℝ K := (convex_closedBall z eps).linear_preimage T.toLinearMap
  have hn : K.Nonempty := by
    obtain ⟨f, hf⟩ := hne
    exact ⟨f, (hk f).mpr hf⟩
  obtain ⟨f, hf, hmin⟩ := exists_norm_eq_iInf_of_complete_convex hn hc.isComplete hv (0 : H)
  refine ⟨f, (hk f).mp hf, ?_⟩
  intro g hg
  have hi := ciInf_le (show BddBelow (Set.range fun w : K => ‖(0 : H) - (w : H)‖) from
    ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩) (⟨g, (hk g).mpr hg⟩ : K)
  simpa only [zero_sub, norm_neg] using hmin.trans_le hi
end SWERadius
