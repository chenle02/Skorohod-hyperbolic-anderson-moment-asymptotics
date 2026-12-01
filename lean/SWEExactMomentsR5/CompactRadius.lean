module
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section
set_option autoImplicit false
open Set Metric Topology
namespace SWERadiusCompact
variable {H B : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [NormedAddCommGroup B] [NormedSpace ℝ B]
noncomputable def rieszWeak : WeakDual ℝ H → WeakSpace ℝ H :=
  fun w => toWeakSpace ℝ H ((InnerProductSpace.toDual ℝ H).symm (WeakDual.toStrongDual w))
theorem rieszWeak_continuous : Continuous (rieszWeak (H := H)) := by
  apply WeakBilin.continuous_of_continuous_eval
  intro l
  have he : (fun w : WeakDual ℝ H => l (rieszWeak w)) =
      (fun w : WeakDual ℝ H => w ((InnerProductSpace.toDual ℝ H).symm l)) := by
    funext w
    change l ((InnerProductSpace.toDual ℝ H).symm (WeakDual.toStrongDual w)) = _
    rw [← InnerProductSpace.toDual_symm_apply, real_inner_comm,
      InnerProductSpace.toDual_symm_apply]
    rfl
  change Continuous (fun w : WeakDual ℝ H => l (rieszWeak w))
  rw [he]
  exact WeakDual.eval_continuous _
theorem weak_ball_compact (r : ℝ) :
    IsCompact (toWeakSpace ℝ H '' closedBall (0 : H) r) := by
  have hc := (WeakDual.isCompact_closedBall (𝕜 := ℝ) (0 : StrongDual ℝ H) r).image
    (rieszWeak_continuous (H := H))
  convert hc using 1
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨StrongDual.toWeakDual (InnerProductSpace.toDual ℝ H y), ?_, ?_⟩
    · simpa only [mem_preimage, StrongDual.toStrongDual_toWeakDual, mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map] using hy
    · simp [rieszWeak]
  · rintro ⟨w, hw, rfl⟩
    refine ⟨(InnerProductSpace.toDual ℝ H).symm (WeakDual.toStrongDual w), ?_, rfl⟩
    simpa only [mem_preimage, mem_closedBall, dist_zero_right,
      LinearIsometryEquiv.norm_map] using hw
theorem image_ball_closed (T : H →L[ℝ] B) (r : ℝ) :
    IsClosed (T '' closedBall (0 : H) r) := by
  have hc := (weak_ball_compact (H := H) r).image (WeakSpace.map T).continuous
  have hc' : IsCompact (toWeakSpace ℝ B '' (T '' closedBall (0 : H) r)) := by
    have he : (fun x => WeakSpace.map T (toWeakSpace ℝ H x)) = (fun x => toWeakSpace ℝ B (T x)) := rfl
    simpa only [Set.image_image, he] using hc
  have hp := hc'.isClosed.preimage (toWeakSpaceCLM ℝ B).continuous
  have he : (toWeakSpaceCLM ℝ B : B → WeakSpace ℝ B) = toWeakSpace ℝ B := rfl
  rw [he, Set.preimage_image_eq _ (toWeakSpace ℝ B).injective] at hp
  exact hp
theorem image_ball_compact (T : H →L[ℝ] B) (hT : IsCompactOperator T) (r : ℝ) :
    IsCompact (T '' closedBall (0 : H) r) := by
  have hc := hT.isCompact_closure_image_closedBall r
  simp only [ContinuousLinearMap.coe_coe] at hc
  rwa [(image_ball_closed T r).closure_eq] at hc
theorem approximation_sublevel_closed (T : H →L[ℝ] B) (hT : IsCompactOperator T)
    (r eps : ℝ) (heps : 0 ≤ eps) :
    IsClosed {z : B | ∃ f : H, ‖f‖ ≤ r ∧ ‖z - T f‖ ≤ eps} := by
  have he : {z : B | ∃ f : H, ‖f‖ ≤ r ∧ ‖z - T f‖ ≤ eps} =
      cthickening eps (T '' closedBall (0 : H) r) := by
    rw [(image_ball_compact T hT r).cthickening_eq_biUnion_closedBall heps]
    ext z
    simp only [mem_ofPred_eq, mem_iUnion, mem_image, mem_closedBall, dist_zero_right,
      dist_eq_norm, sub_zero]
    constructor
    · rintro ⟨f, hf, hz⟩
      exact ⟨T f, ⟨f, hf, rfl⟩, hz⟩
    · rintro ⟨y, ⟨f, hf, rfl⟩, hz⟩
      exact ⟨f, hf, hz⟩
  rw [he]
  exact isClosed_cthickening
end SWERadiusCompact
