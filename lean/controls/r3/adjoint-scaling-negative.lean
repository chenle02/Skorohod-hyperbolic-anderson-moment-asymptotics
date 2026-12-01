module
public import SWEExactMomentsR3.Adjoint
public import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
open SWEExactMomentsR3.Adjoint
namespace AdjointControl

def b : HilbertBasis Unit ℝ ℝ := (OrthonormalBasis.singleton Unit ℝ).toHilbertBasis

def twice : ℝ →ₗ.[ℝ] ℝ := ((2 : ℝ) • LinearMap.id).toPMap ⊤

theorem twice_domain : (3 : ℝ) ∈ twice.adjoint.domain := by
  have hb : ∀ i, b i ∈ twice.domain := by intro i; trivial
  have hspan : Submodule.span ℝ (Set.range b) = twice.domain := by
    change Submodule.span ℝ (Set.range b) = ⊤
    apply Submodule.eq_top_iff'.2
    intro x
    have hone : (1 : ℝ) ∈ Submodule.span ℝ (Set.range b) := by
      have := Submodule.subset_span (R := ℝ) (s := Set.range b) (Set.mem_range_self ())
      simp [b, OrthonormalBasis.coe_toHilbertBasis]
    simpa using Submodule.smul_mem (Submodule.span ℝ (Set.range b)) x hone
  apply (adjoint_domain_iff_square_summable b twice hb hspan 3).2
  exact (hasSum_fintype _).summable

set_option backward.isDefEq.respectTransparency false in
theorem twice_norm : ‖twice.adjoint ⟨3, twice_domain⟩‖ ^ 2 = 36 := by
  have hh := (adjoint_hasSum_and_norm b twice (fun _ => by trivial) 3 twice_domain).2
  norm_num [b, twice, OrthonormalBasis.coe_toHilbertBasis, real_inner_eq_re_inner,
    RCLike.inner_apply, tsum_fintype] at hh ⊢
  have hval : twice ⟨1, by trivial⟩ = 2 := by
    dsimp only [twice]
    rw [LinearMap.toPMap_apply]
    norm_num
  rw [hval] at hh
  norm_num at hh
  exact hh

-- Corrupt the norm by dropping the derivative's factor two.
example : ‖twice.adjoint ⟨3, twice_domain⟩‖ ^ 2 = 9 := by
  rw [twice_norm]
  norm_num

end AdjointControl
