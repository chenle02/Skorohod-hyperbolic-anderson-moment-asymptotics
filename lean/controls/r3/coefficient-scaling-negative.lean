module
public import SWEExactMomentsR3.Adjoint
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

set_option autoImplicit false
@[expose] public section
noncomputable section
open SWEExactMomentsR3.Adjoint
namespace CoefficientControl

/-- Multiplication by two onto the actual full closed subspace. -/
def twiceOnto : ℝ ≃ₗ[ℝ] (⊤ : Submodule ℝ ℝ) where
  toFun x := ⟨2 * x, by trivial⟩
  invFun y := (y : ℝ) / 2
  map_add' x y := by apply Subtype.ext; dsimp; ring
  map_smul' c x := by apply Subtype.ext; dsimp; ring
  left_inv x := by dsimp; ring
  right_inv y := by apply Subtype.ext; dsimp; ring

/-- The scale is four, not one: this checks the norm-square convention. -/
theorem scale_four (c : ℝ) : ‖twiceOnto c‖ ^ 2 = 4 * ‖c‖ ^ 2 := by
  change ‖(2 : ℝ) * c‖ ^ 2 = 4 * ‖c‖ ^ 2
  rw [norm_mul, mul_pow]
  norm_num

/-- Exercise the exposed definition, including inverse rather than forward scaling. -/
theorem extracted_value (x : ℝ) : coefficient ⊤ twiceOnto x = x / 2 := by
  have hp : (⊤ : Submodule ℝ ℝ).orthogonalProjectionOnto x = ⟨x, by trivial⟩ :=
    (⊤ : Submodule ℝ ℝ).orthogonalProjectionOnto_mem_subspace_eq_self ⟨x, by trivial⟩
  change twiceOnto.symm ((⊤ : Submodule ℝ ℝ).orthogonalProjectionOnto x) = x / 2
  rw [hp]
  rfl

theorem extracted_six : coefficient ⊤ twiceOnto 6 = 3 := by
  rw [extracted_value]
  norm_num

/-- A true theorem consumer with a nonunit scale and nonzero input difference. -/
theorem weighted_bound :
    (4 : ℝ) * ‖coefficient ⊤ twiceOnto 6 - coefficient ⊤ twiceOnto 2‖ ^ 2 ≤
      ‖(6 : ℝ) - 2‖ ^ 2 :=
  coefficient_weighted_contraction ⊤ twiceOnto 4 scale_four 6 2

/-- The limit output is the extracted value three, not the input six. -/
theorem extracted_limit {A : Type*} {l : Filter A} {f : A → ℝ}
    (hf : Filter.Tendsto f l (nhds 6)) :
    Filter.Tendsto (fun a => coefficient ⊤ twiceOnto (f a)) l (nhds 3) := by
  simpa only [extracted_six] using
    coefficient_tendsto ⊤ twiceOnto 4 (by norm_num) scale_four hf

-- Corrupt the inverse normalization: pretending extraction leaves six unchanged.
example : coefficient ⊤ twiceOnto 6 = 6 := by
  rw [extracted_six]
  norm_num

end CoefficientControl
