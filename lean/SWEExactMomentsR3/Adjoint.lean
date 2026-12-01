module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.l2Space

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
open LinearPMap
namespace SWEExactMomentsR3.Adjoint

variable {ι E F : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The coefficient criterion for the adjoint of an operator whose domain is
exactly the finite span of a complete orthonormal family. -/
theorem adjoint_domain_iff_square_summable
    (b : HilbertBasis ι ℝ E) (T : E →ₗ.[ℝ] F)
    (hb : ∀ i, b i ∈ T.domain)
    (hdom : Submodule.span ℝ (Set.range b) = T.domain) (h : F) :
    h ∈ T.adjoint.domain ↔
      Summable (fun i => (inner ℝ h (T ⟨b i, hb i⟩)) ^ 2) := by
  have hdense : Dense (T.domain : Set E) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top, ← hdom]
    exact b.dense_span
  constructor
  · intro hh
    let z := T.adjoint ⟨h, hh⟩
    have hz : ∀ i, inner ℝ h (T ⟨b i, hb i⟩) = inner ℝ (b i) z := by
      intro i
      rw [← T.adjoint_isFormalAdjoint hdense ⟨h, hh⟩ ⟨b i, hb i⟩]
      exact real_inner_comm _ _
    simpa only [hz, pow_two, real_inner_comm z] using b.summable_inner_mul_inner z z
  · intro ha
    let a : ι → ℝ := fun i => inner ℝ h (T ⟨b i, hb i⟩)
    have halp : Memℓp a 2 := memℓp_gen (by simpa [a, Real.rpow_natCast] using ha)
    let al : lp (fun _ : ι => ℝ) 2 := ⟨a, halp⟩
    let z : E := b.repr.symm al
    have hz : ∀ i, inner ℝ z (b i) = a i := by
      intro i
      rw [real_inner_comm, ← b.repr_apply_apply]
      exact congrArg (fun f : lp (fun _ : ι => ℝ) 2 => f i) (b.repr.apply_symm_apply al)
    have hspan : Submodule.span ℝ (Set.range (fun i => (⟨b i, hb i⟩ : T.domain))) = ⊤ :=
      (Submodule.span_range_subtype_eq_top_iff T.domain hb).2 hdom
    have heq : (innerSL ℝ z).toLinearMap.comp T.domain.subtype = (innerSL ℝ h).toLinearMap.comp T.toFun := by
      apply LinearMap.ext_on_range hspan
      exact hz
    apply T.mem_adjoint_domain_of_exists h
    exact ⟨z, fun v => DFunLike.congr_fun heq v⟩

/-- Exact reconstruction and Parseval identity for the actual adjoint value. -/
theorem adjoint_hasSum_and_norm
    (b : HilbertBasis ι ℝ E) (T : E →ₗ.[ℝ] F)
    (hb : ∀ i, b i ∈ T.domain)
    (h : F) (hh : h ∈ T.adjoint.domain) :
    HasSum (fun i => inner ℝ h (T ⟨b i, hb i⟩) • b i) (T.adjoint ⟨h, hh⟩) ∧
    ‖T.adjoint ⟨h, hh⟩‖ ^ 2 =
      ∑' i, (inner ℝ h (T ⟨b i, hb i⟩)) ^ 2 := by
  have hdense : Dense (T.domain : Set E) :=
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr b.dense_span).mono
      (Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hb i))
  let z := T.adjoint ⟨h, hh⟩
  have hz : ∀ i, inner ℝ h (T ⟨b i, hb i⟩) = inner ℝ (b i) z := by
    intro i
    rw [← T.adjoint_isFormalAdjoint hdense ⟨h, hh⟩ ⟨b i, hb i⟩]
    exact real_inner_comm _ _
  constructor
  · simpa only [b.repr_apply_apply, ← hz] using b.hasSum_repr z
  · simpa only [hz, pow_two, real_inner_comm z, real_inner_self_eq_norm_sq]
      using (b.tsum_inner_mul_inner z z).symm

omit [CompleteSpace E] in
/-- A duality identity on a graph extends to its closure, since both sides
are continuous in the graph's two ambient coordinates. -/
theorem duality_of_graph_closure
    (S T : E →ₗ.[ℝ] F)
    (hgraph : T.graph ≤ S.graph.topologicalClosure)
    (h : F) (z : E)
    (hz : ∀ v : S.domain, inner ℝ z (v : E) = inner ℝ h (S v)) :
    ∀ v : T.domain, inner ℝ z (v : E) = inner ℝ h (T v) := by
  have hc : IsClosed {p : E × F | inner ℝ z p.1 = inner ℝ h p.2} :=
    isClosed_eq (continuous_const.inner continuous_fst)
      (continuous_const.inner continuous_snd)
  have hs : (S.graph : Set (E × F)) ⊆
      {p : E × F | inner ℝ z p.1 = inner ℝ h p.2} := by
    intro p hp
    obtain ⟨v, hv⟩ := S.mem_graph_iff'.1 hp
    rw [← hv]
    exact hz v
  intro v
  exact closure_minimal hs hc (hgraph (T.mem_graph v))

/-- Passing from an operator to an extension with graph-dense original
 domain preserves its adjoint domain. The density assumption refers to the
 graph, not just the input-space topology. -/
theorem adjoint_domain_eq_of_graph_core
    (S T : E →ₗ.[ℝ] F) (hST : S ≤ T)
    (hgraph : T.graph ≤ S.graph.topologicalClosure)
    (hS : Dense (S.domain : Set E)) :
    S.adjoint.domain = T.adjoint.domain := by
  have hT : Dense (T.domain : Set E) := hS.mono hST.1
  ext h
  constructor
  · intro hh
    apply T.mem_adjoint_domain_of_exists h
    refine ⟨S.adjoint ⟨h, hh⟩, duality_of_graph_closure S T hgraph h _ ?_⟩
    exact S.adjoint_isFormalAdjoint hS ⟨h, hh⟩
  · intro hh
    apply S.mem_adjoint_domain_of_exists h
    refine ⟨T.adjoint ⟨h, hh⟩, ?_⟩
    intro v
    have ht := T.adjoint_isFormalAdjoint hT ⟨h, hh⟩ ⟨v, hST.1 v.property⟩
    simpa only [← hST.2 (show (v : E) = (⟨v, hST.1 v.property⟩ : T.domain) from rfl)] using ht

/-- Coefficient criterion for the full operator, derived from an actual
 finite-span graph core rather than assuming its divergence-domain criterion. -/
theorem adjoint_domain_iff_square_summable_of_graph_core
    (b : HilbertBasis ι ℝ E) (S T : E →ₗ.[ℝ] F)
    (hb : ∀ i, b i ∈ S.domain)
    (hdom : Submodule.span ℝ (Set.range b) = S.domain)
    (hST : S ≤ T) (hgraph : T.graph ≤ S.graph.topologicalClosure) (h : F) :
    h ∈ T.adjoint.domain ↔
      Summable (fun i => (inner ℝ h (S ⟨b i, hb i⟩)) ^ 2) := by
  have hS : Dense (S.domain : Set E) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top, ← hdom]
    exact b.dense_span
  rw [← adjoint_domain_eq_of_graph_core S T hST hgraph hS]
  exact adjoint_domain_iff_square_summable b S hb hdom h

section Coefficients
omit [CompleteSpace E]
variable {C : Type*} [NormedAddCommGroup C] [InnerProductSpace ℝ C]

/-- The coefficient map is the inverse of the chaos isometry on its range,
composed with the actual orthogonal projection. Continuity is not assumed. -/
def coefficient (Q : Submodule ℝ E) [CompleteSpace Q]
    (U : C ≃ₗ[ℝ] Q) : E →ₗ[ℝ] C :=
  U.symm.toLinearMap.comp Q.orthogonalProjectionOnto.toLinearMap

/-- The normalization weight is retained exactly when extracting coefficients. -/
theorem coefficient_weighted_contraction (Q : Submodule ℝ E) [CompleteSpace Q]
    (U : C ≃ₗ[ℝ] Q) (w : ℝ)
    (hscale : ∀ c : C, ‖U c‖ ^ 2 = w * ‖c‖ ^ 2) (x y : E) :
    w * ‖coefficient Q U x - coefficient Q U y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
  rw [← _root_.map_sub, ← hscale]
  simp only [coefficient, LinearMap.comp_apply, LinearEquiv.coe_coe,
    ContinuousLinearMap.coe_coe, LinearEquiv.apply_symm_apply]
  exact pow_le_pow_left₀ (norm_nonneg _) (Q.norm_orthogonalProjectionOnto_apply_le _) _

/-- A positive scaled isometry yields continuous coefficient extraction,
without a separate boundedness hypothesis on its algebraic inverse. -/
theorem coefficient_continuous (Q : Submodule ℝ E) [CompleteSpace Q]
    (U : C ≃ₗ[ℝ] Q) (w : ℝ) (hw : 0 < w)
    (hscale : ∀ c : C, ‖U c‖ ^ 2 = w * ‖c‖ ^ 2) :
    Continuous (coefficient Q U) := by
  have hsqrt : 0 < Real.sqrt w := Real.sqrt_pos.2 hw
  have hn (c : C) : ‖U c‖ = Real.sqrt w * ‖c‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hsqrt.le (norm_nonneg _))).1
    rw [mul_pow, Real.sq_sqrt hw.le, hscale]
  have hbound : ∀ x : E, ‖coefficient Q U x‖ ≤ (Real.sqrt w)⁻¹ * ‖x‖ := by
    intro x
    rw [← div_eq_inv_mul]
    apply (le_div_iff₀ hsqrt).2
    rw [mul_comm, ← hn]
    simpa [coefficient] using Q.norm_orthogonalProjectionOnto_apply_le x
  exact ((coefficient Q U).mkContinuous _ hbound).continuous

/-- The coefficient limits used in the kernel identification follow from the
normalization and projection, rather than assuming continuity of extraction. -/
theorem coefficient_tendsto (Q : Submodule ℝ E) [CompleteSpace Q]
    (U : C ≃ₗ[ℝ] Q) (w : ℝ) (hw : 0 < w)
    (hscale : ∀ c : C, ‖U c‖ ^ 2 = w * ‖c‖ ^ 2)
    {A : Type*} {l : Filter A} {f : A → E} {x : E}
    (hf : Filter.Tendsto f l (nhds x)) :
    Filter.Tendsto (fun a => coefficient Q U (f a)) l (nhds (coefficient Q U x)) :=
  ((coefficient_continuous Q U w hw hscale).tendsto x).comp hf

end Coefficients
end SWEExactMomentsR3.Adjoint
