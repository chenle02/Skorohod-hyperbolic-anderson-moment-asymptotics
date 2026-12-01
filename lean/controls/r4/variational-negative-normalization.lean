module
public import SWEExactMomentsR4.Variational
public import Mathlib.Tactic.NormNum

set_option autoImplicit false
@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped MeasureTheory
open SWEExactMomentsR4.Variational
namespace VariationalControl

local notation "mu0" => Measure.dirac (0 : ℝ)
def test : Unit → ℝ → ℝ := fun _ _ => 1

theorem test_mem (i : Unit) : MemLp (test i) 2 mu0 := memLp_const (1 : ℝ)
theorem test_normalized (i : Unit) : (∫ x, (test i x) ^ 2 ∂mu0) = 1 := by simp [test]

/-- An explicit value obtained from the actual integral and supremum definitions. -/
theorem constant_value (c k : ℝ) :
    rayleigh mu0 test (fun _ => k) (fun _ => c) = c - k := by
  simp [rayleigh, form, test]

theorem zero_calibration : rayleigh mu0 test (fun _ => 0) (fun _ => 0) = 0 :=
  rayleigh_zero mu0 test (fun _ => 0) test_mem test_normalized
    (fun _ => le_rfl) (fun _ he => ⟨(), he.le⟩)

/-- Nonzero perturbation saturates the Lipschitz constant with normalized L2 tests. -/
theorem exact_lipschitz :
    |rayleigh mu0 test (fun _ => 0) (fun _ => 2) -
      rayleigh mu0 test (fun _ => 0) (fun _ => 5)| ≤ 3 :=
  rayleigh_lipschitz mu0 test (fun _ => 0) (fun _ => 2) (fun _ => 5) 2 5 3
    test_mem test_normalized (fun _ => le_rfl)
    aestronglyMeasurable_const (Filter.Eventually.of_forall (fun _ => by norm_num))
    aestronglyMeasurable_const (Filter.Eventually.of_forall (fun _ => by norm_num))
    (Filter.Eventually.of_forall (fun _ => by norm_num))

/-- The actual square-root Rayleigh consumer includes the zero potential. -/
theorem exact_sqrt_comparison :
    |Real.sqrt (rayleigh mu0 test (fun _ => 0) (fun _ => 0)) -
      Real.sqrt (rayleigh mu0 test (fun _ => 0) (fun _ => 4))| ≤ Real.sqrt 4 :=
  rayleigh_sqrt_lipschitz mu0 test (fun _ => 0) (fun _ => 0) (fun _ => 4) 0 4 4
    (by norm_num) test_mem test_normalized (fun _ => le_rfl)
    (fun _ he => ⟨(), he.le⟩)
    aestronglyMeasurable_const (Filter.Eventually.of_forall (fun _ => by norm_num))
    (Filter.Eventually.of_forall (fun _ => by norm_num))
    aestronglyMeasurable_const (Filter.Eventually.of_forall (fun _ => by norm_num))
    (Filter.Eventually.of_forall (fun _ => by norm_num))
    (Filter.Eventually.of_forall (fun _ => by norm_num))

/-- beta is genuinely negative, and the error remains inside its square root. -/
theorem negative_beta :
    Real.sqrt 1 - Real.sqrt 4 ≤ Real.sqrt (max (-3 : ℝ) 0) :=
  sqrt_positive_part_lower 1 (-3) 4 (by norm_num) (by norm_num) (by norm_num)

theorem large_test_mem (i : Unit) :
    MemLp (fun _ : ℝ => (2 : ℝ)) 2 mu0 := memLp_const (2 : ℝ)

-- L2 membership alone does not normalize the test: its square integral is4.
-- Dropping unit normalization would falsely bound this actual supremum by1.
example : rayleigh mu0 (fun (_ : Unit) (_ : ℝ) => 2) (fun _ => 0) (fun _ => 1) ≤ 1 := by
  norm_num [rayleigh, form]

end VariationalControl
