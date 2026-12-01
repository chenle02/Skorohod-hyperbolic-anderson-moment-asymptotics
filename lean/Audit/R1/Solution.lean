import Mathlib
import SWEExactMoments.QuadraticMargin



noncomputable section

set_option autoImplicit false

namespace SWECompanionAudit.SWEExactMoments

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
  exact _root_.SWEExactMoments.sqrt_growth_le_quarter_square hC ha
/-- The chosen margin is strictly positive, at most one half, and costs no
more than the prescribed accuracy over the chosen control ball. -/
theorem quadraticMargin_bounds {C ε : ℝ} (hε : 0 < ε) :
    0 < quadraticMargin C ε ∧ quadraticMargin C ε ≤ 1 / 2 ∧
      quadraticMargin C ε * (controlRadius C) ^ 2 ≤ ε := by
  exact _root_.SWEExactMoments.quadraticMargin_bounds hε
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
  exact _root_.SWEExactMoments.quadratic_margin_at_max_threshold size F hsize hC hD hε hglobal hlocal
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
  exact _root_.SWEExactMoments.uniform_quadratic_margin size F hsize hC hD hglobal hlocal hε
end SWECompanionAudit.SWEExactMoments
