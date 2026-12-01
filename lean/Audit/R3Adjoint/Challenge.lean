import Mathlib


set_option autoImplicit false

noncomputable section
open scoped RealInnerProductSpace
open LinearPMap
namespace SWECompanionAudit.SWEExactMomentsR3.Adjoint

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
  sorry
/-- Exact reconstruction and Parseval identity for the actual adjoint value. -/
theorem adjoint_hasSum_and_norm
    (b : HilbertBasis ι ℝ E) (T : E →ₗ.[ℝ] F)
    (hb : ∀ i, b i ∈ T.domain)
    (h : F) (hh : h ∈ T.adjoint.domain) :
    HasSum (fun i => inner ℝ h (T ⟨b i, hb i⟩) • b i) (T.adjoint ⟨h, hh⟩) ∧
    ‖T.adjoint ⟨h, hh⟩‖ ^ 2 =
      ∑' i, (inner ℝ h (T ⟨b i, hb i⟩)) ^ 2 := by
  sorry
omit [CompleteSpace E] in
/-- A duality identity on a graph extends to its closure, since both sides
are continuous in the graph's two ambient coordinates. -/
theorem duality_of_graph_closure
    (S T : E →ₗ.[ℝ] F)
    (hgraph : T.graph ≤ S.graph.topologicalClosure)
    (h : F) (z : E)
    (hz : ∀ v : S.domain, inner ℝ z (v : E) = inner ℝ h (S v)) :
    ∀ v : T.domain, inner ℝ z (v : E) = inner ℝ h (T v) := by
  sorry
/-- Passing from an operator to an extension with graph-dense original
 domain preserves its adjoint domain. The density assumption refers to the
 graph, not just the input-space topology. -/
theorem adjoint_domain_eq_of_graph_core
    (S T : E →ₗ.[ℝ] F) (hST : S ≤ T)
    (hgraph : T.graph ≤ S.graph.topologicalClosure)
    (hS : Dense (S.domain : Set E)) :
    S.adjoint.domain = T.adjoint.domain := by
  sorry
/-- Coefficient criterion for the full operator, derived from an actual
 finite-span graph core rather than assuming its divergence-domain criterion. -/
theorem adjoint_domain_iff_square_summable_of_graph_core
    (b : HilbertBasis ι ℝ E) (S T : E →ₗ.[ℝ] F)
    (hb : ∀ i, b i ∈ S.domain)
    (hdom : Submodule.span ℝ (Set.range b) = S.domain)
    (hST : S ≤ T) (hgraph : T.graph ≤ S.graph.topologicalClosure) (h : F) :
    h ∈ T.adjoint.domain ↔
      Summable (fun i => (inner ℝ h (S ⟨b i, hb i⟩)) ^ 2) := by
  sorry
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
  sorry
/-- A positive scaled isometry yields continuous coefficient extraction,
without a separate boundedness hypothesis on its algebraic inverse. -/
theorem coefficient_continuous (Q : Submodule ℝ E) [CompleteSpace Q]
    (U : C ≃ₗ[ℝ] Q) (w : ℝ) (hw : 0 < w)
    (hscale : ∀ c : C, ‖U c‖ ^ 2 = w * ‖c‖ ^ 2) :
    Continuous (coefficient Q U) := by
  sorry
/-- The coefficient limits used in the kernel identification follow from the
normalization and projection, rather than assuming continuity of extraction. -/
theorem coefficient_tendsto (Q : Submodule ℝ E) [CompleteSpace Q]
    (U : C ≃ₗ[ℝ] Q) (w : ℝ) (hw : 0 < w)
    (hscale : ∀ c : C, ‖U c‖ ^ 2 = w * ‖c‖ ^ 2)
    {A : Type*} {l : Filter A} {f : A → E} {x : E}
    (hf : Filter.Tendsto f l (nhds x)) :
    Filter.Tendsto (fun a => coefficient Q U (f a)) l (nhds (coefficient Q U x)) := by
  sorry
end Coefficients
end SWECompanionAudit.SWEExactMomentsR3.Adjoint
