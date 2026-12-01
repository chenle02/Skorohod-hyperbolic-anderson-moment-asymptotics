module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SWEExactMoments

/-- The explicit radius beyond which square-root growth is bounded by one
quarter of the quadratic cost. -/
def controlRadius (C : ℝ) : ℝ := 4 * (C + 1)

/-- A positive margin chosen before the large-parameter threshold. -/
def quadraticMargin (C ε : ℝ) : ℝ :=
  min (1 / 2) (ε / ((controlRadius C) ^ 2 + 1))

/-- A square-root growth bound leaves a fixed quadratic reserve outside
the explicit control ball. -/
theorem sqrt_growth_le_quarter_square {C a : ℝ} (hC : 0 ≤ C)
    (ha : controlRadius C ≤ a) :
    Real.sqrt (C * a + 1) ≤ a ^ 2 / 4 := by
  have ha4 : 4 ≤ a := by dsimp [controlRadius] at ha; linarith
  have ha0 : 0 ≤ a := by linarith
  have hCa : C ≤ a / 4 := by dsimp [controlRadius] at ha; linarith
  have hprod : C * a ≤ a ^ 2 / 4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hCa) ha0]
  have hasq : 16 ≤ a ^ 2 := by nlinarith
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  · nlinarith [mul_nonneg (sq_nonneg a) (show 0 ≤ a ^ 2 - 8 by linarith)]

/-- The chosen margin is strictly positive, at most one half, and costs no
more than the prescribed accuracy over the chosen control ball. -/
theorem quadraticMargin_bounds {C ε : ℝ} (hε : 0 < ε) :
    0 < quadraticMargin C ε ∧ quadraticMargin C ε ≤ 1 / 2 ∧
      quadraticMargin C ε * (controlRadius C) ^ 2 ≤ ε := by
  have hden : 0 < (controlRadius C) ^ 2 + 1 := by positivity
  have hpos : 0 < quadraticMargin C ε := by
    exact lt_min (by norm_num) (div_pos hε hden)
  have hhalf : quadraticMargin C ε ≤ 1 / 2 := min_le_left _ _
  have hdiv : quadraticMargin C ε ≤ ε / ((controlRadius C) ^ 2 + 1) :=
    min_le_right _ _
  have hmul : quadraticMargin C ε * ((controlRadius C) ^ 2 + 1) ≤ ε :=
    (le_div_iff₀ hden).mp hdiv
  exact ⟨hpos, hhalf, by nlinarith⟩

/-- At the maximum of two supplied thresholds, the explicit margin holds
uniformly over arbitrary controls. Only the one chosen bounded-control ball
and accuracy are needed for this assembly. -/
theorem quadratic_margin_at_max_threshold {ι : Type*}
    (size : ι → ℝ) (F : ℝ → ι → ℝ) {C D ε Rg Rb : ℝ}
    (hsize : ∀ f, 0 ≤ size f) (hC : 0 ≤ C) (hD : 0 ≤ D) (hε : 0 < ε)
    (hglobal : ∀ R : ℝ, Rg ≤ R → ∀ f,
      F R f ≤ Real.sqrt (C * size f + 1))
    (hlocal : ∀ R : ℝ, Rb ≤ R → ∀ f, size f ≤ controlRadius C →
      F R f ≤ D + (size f) ^ 2 / 2 + ε / 2) :
    ∀ R : ℝ, max Rg Rb ≤ R → ∀ f,
      F R f ≤ D + ε + (1 - quadraticMargin C ε) * (size f) ^ 2 / 2 := by
  obtain ⟨hηpos, hηhalf, hηcost⟩ := quadraticMargin_bounds (C := C) hε
  have hK : 0 < controlRadius C := by dsimp [controlRadius]; linarith
  intro R hR f
  have hRglobal : Rg ≤ R := (le_max_left _ _).trans hR
  have hRlocal : Rb ≤ R := (le_max_right _ _).trans hR
  by_cases hf : size f ≤ controlRadius C
  · have hsq : (size f) ^ 2 ≤ (controlRadius C) ^ 2 := by
      nlinarith [hsize f]
    have hsmall := hlocal R hRlocal f hf
    have hcost : quadraticMargin C ε * (size f) ^ 2 ≤ ε := by
      nlinarith [mul_nonneg hηpos.le (sub_nonneg.mpr hsq)]
    nlinarith
  · have hlarge : F R f ≤ (size f) ^ 2 / 4 :=
      (hglobal R hRglobal f).trans
        (sqrt_growth_le_quarter_square hC (le_of_not_ge hf))
    have hcost := mul_le_mul_of_nonneg_right hηhalf (sq_nonneg (size f))
    nlinarith

/-- Supplement Step 4's deterministic deduction. The observable may depend
on the complete control, not merely its size. The analytic global growth and
uniform bounded-control estimates are explicit hypotheses. -/
theorem uniform_quadratic_margin {ι : Type*}
    (size : ι → ℝ) (F : ℝ → ι → ℝ) {C D : ℝ}
    (hsize : ∀ f, 0 ≤ size f) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hglobal : ∃ Rg : ℝ, 0 < Rg ∧
      ∀ R : ℝ, Rg ≤ R → ∀ f, F R f ≤ Real.sqrt (C * size f + 1))
    (hlocal : ∀ K : ℝ, 0 < K → ∀ δ : ℝ, 0 < δ →
      ∃ Rb : ℝ, 0 < Rb ∧ ∀ R : ℝ, Rb ≤ R →
        ∀ f, size f ≤ K → F R f ≤ D + (size f) ^ 2 / 2 + δ)
    {ε : ℝ} (hε : 0 < ε) :
    0 < quadraticMargin C ε ∧ quadraticMargin C ε ≤ 1 / 2 ∧
      ∃ R0 : ℝ, 0 < R0 ∧ ∀ R : ℝ, R0 ≤ R → ∀ f,
        F R f ≤ D + ε + (1 - quadraticMargin C ε) * (size f) ^ 2 / 2 := by
  obtain ⟨hηpos, hηhalf, _⟩ := quadraticMargin_bounds (C := C) hε
  have hK : 0 < controlRadius C := by dsimp [controlRadius]; linarith
  obtain ⟨Rg, hRg, hg⟩ := hglobal
  obtain ⟨Rb, hRb, hb⟩ := hlocal (controlRadius C) hK (ε / 2) (by linarith)
  refine ⟨hηpos, hηhalf, max Rg Rb, lt_of_lt_of_le hRg (le_max_left _ _), ?_⟩
  exact quadratic_margin_at_max_threshold size F hsize hC hD hε hg hb

end SWEExactMoments
