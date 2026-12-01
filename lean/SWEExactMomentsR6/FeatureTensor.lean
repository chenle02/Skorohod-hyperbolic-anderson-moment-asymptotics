module

public import SWEExactMomentsR5.FeaturePotential
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Algebra.Module.Submodule.EqLocus
import Mathlib.Tactic

@[expose] public section
set_option autoImplicit false

open MeasureTheory Set Topology
open scoped ENNReal BigOperators

namespace SWEColored

/-- The single-feature measure is sigma finite on the positive-scale space. -/
theorem featureMeasure_sigmaFinite (α β : ℝ) : SigmaFinite (featureMeasure α β) := by
  have : LocallyCompactSpace (Ioi (0 : ℝ)) := isOpen_Ioi.locallyCompactSpace
  have := featureMeasure_finiteOnCompacts α β
  infer_instance

/-- Product of n copies of the concrete feature measure. -/
noncomputable def featureTensorMeasure (α β : ℝ) (n : ℕ) :
    Measure (Fin n → FeatureIndex) :=
  Measure.pi fun _ => featureMeasure α β

/-- The real L² space of kernels on n feature coordinates. -/
noncomputable abbrev FeatureTensor (α β : ℝ) (n : ℕ) :=
  Lp ℝ 2 (featureTensorMeasure α β n)

/-- Reordering the feature coordinates preserves their product measure. -/
theorem measurePreserving_featurePerm (α β : ℝ) {n : ℕ}
    (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun e : Fin n → FeatureIndex => fun j => e (σ j))
      (featureTensorMeasure α β n) (featureTensorMeasure α β n) := by
  have := featureMeasure_sigmaFinite α β
  have hp := measurePreserving_piCongrLeft (fun _ : Fin n => featureMeasure α β) σ.symm
  have heq : (fun e : Fin n → FeatureIndex => fun j => e (σ j)) =
      MeasurableEquiv.piCongrLeft (fun _ : Fin n => FeatureIndex) σ.symm := by
    funext e j
    simpa only [Equiv.symm_apply_apply] using
      (MeasurableEquiv.piCongrLeft_apply_apply σ.symm
        (β := fun _ : Fin n => FeatureIndex) e (σ j)).symm
  rw [heq]
  exact hp

/-- Pullback along a feature-coordinate permutation is a real linear isometry. -/
noncomputable def featureTensorPerm (α β : ℝ) {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    FeatureTensor α β n →ₗᵢ[ℝ] FeatureTensor α β n :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (measurePreserving_featurePerm α β σ)

theorem featureTensorPerm_apply_ae (α β : ℝ) {n : ℕ} (σ : Equiv.Perm (Fin n))
    (f : FeatureTensor α β n) :
    (featureTensorPerm α β σ f : (Fin n → FeatureIndex) → ℝ) =ᵐ[featureTensorMeasure α β n]
      fun e => f (fun j => e (σ j)) := by
  exact Lp.coeFn_compMeasurePreserving f (measurePreserving_featurePerm α β σ)

theorem featureTensorPerm_comp (α β : ℝ) {n : ℕ} (σ τ : Equiv.Perm (Fin n))
    (f : FeatureTensor α β n) :
    featureTensorPerm α β σ (featureTensorPerm α β τ f) =
      featureTensorPerm α β (σ * τ) f := by
  exact (Lp.compMeasurePreserving_comp_apply f
    (measurePreserving_featurePerm α β τ) (measurePreserving_featurePerm α β σ)).symm

/-- Symmetric L² kernels are the common fixed submodule for all coordinate permutations. -/
noncomputable def SymmetricFeatureTensor (α β : ℝ) (n : ℕ) : Submodule ℝ (FeatureTensor α β n) :=
  ⨅ σ : Equiv.Perm (Fin n),
    LinearMap.eqLocus (featureTensorPerm α β σ).toLinearMap LinearMap.id

theorem mem_symmetricFeatureTensor (α β : ℝ) {n : ℕ} (f : FeatureTensor α β n) :
    f ∈ SymmetricFeatureTensor α β n ↔ ∀ σ : Equiv.Perm (Fin n), featureTensorPerm α β σ f = f := by
  simp only [SymmetricFeatureTensor, Submodule.mem_iInf, LinearMap.mem_eqLocus,
    LinearIsometry.coe_toLinearMap, LinearMap.id_apply]

/-- The averaged permutation symmetrization, with membership in the symmetric
L² submodule proved. -/
noncomputable def symmetrizeFeatureTensor (α β : ℝ) {n : ℕ} (f : FeatureTensor α β n) :
    SymmetricFeatureTensor α β n := by
  classical
  refine ⟨(n.factorial : ℝ)⁻¹ •
    (∑ σ : Equiv.Perm (Fin n), featureTensorPerm α β σ f), ?_⟩
  rw [mem_symmetricFeatureTensor]
  intro τ
  rw [map_smul, map_sum]
  congr 1
  calc
    _ = ∑ σ : Equiv.Perm (Fin n), featureTensorPerm α β (τ * σ) f :=
      Finset.sum_congr rfl fun σ _ => featureTensorPerm_comp α β τ σ f
    _ = _ := Fintype.sum_equiv (Equiv.mulLeft τ) _ _ (fun _ => rfl)

/-- Symmetrization is represented almost everywhere by the pointwise average. -/
theorem symmetrizeFeatureTensor_apply_ae (α β : ℝ) {n : ℕ} (f : FeatureTensor α β n) :
    (↑(symmetrizeFeatureTensor α β f) : FeatureTensor α β n) =ᵐ[featureTensorMeasure α β n]
      fun e => (n.factorial : ℝ)⁻¹ *
        ∑ σ : Equiv.Perm (Fin n), f (fun j => e (σ j)) := by
  let F : Equiv.Perm (Fin n) → FeatureTensor α β n := fun σ => featureTensorPerm α β σ f
  have hperm : ∀ᵐ e ∂featureTensorMeasure α β n,
      ∀ σ : Equiv.Perm (Fin n), (F σ) e = f (fun j => e (σ j)) :=
    ae_all_iff.2 fun σ => featureTensorPerm_apply_ae α β σ f
  have hsum := Lp.coeFn_finsetSum Finset.univ F
  have hscale := Lp.coeFn_smul (n.factorial : ℝ)⁻¹ (∑ σ : Equiv.Perm (Fin n), F σ)
  filter_upwards [hperm, hsum, hscale] with e he hs hc
  change (((n.factorial : ℝ)⁻¹ • ∑ σ : Equiv.Perm (Fin n), F σ) :
    FeatureTensor α β n) e = (n.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n), f (fun j => e (σ j))
  rw [hc]
  simp only [Pi.smul_apply, smul_eq_mul, hs, Finset.sum_apply, he]

/-- Symmetrization fixes an already symmetric L² kernel. -/
theorem symmetrizeFeatureTensor_of_mem (α β : ℝ) {n : ℕ} (f : FeatureTensor α β n)
    (hf : f ∈ SymmetricFeatureTensor α β n) :
    (symmetrizeFeatureTensor α β f : FeatureTensor α β n) = f := by
  have h := (mem_symmetricFeatureTensor α β f).1 hf
  change (n.factorial : ℝ)⁻¹ • (∑ σ : Equiv.Perm (Fin n), featureTensorPerm α β σ f) = f
  simp_rw [h, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

end SWEColored
