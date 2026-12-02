import SWEExactMomentsR6.WaveTheoremOneOneSecondMomentLower

open SWEColored MeasureTheory
set_option autoImplicit false

variable {α β : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

example (M : WaveMomentModel α β Ω P)
    (hα : 0 < α) (hα₁ : α < 1) (hβ : 0 < β) (hβ₁ : β < 1)
    (hLaw : M.RescalingLaw) (hCompare : M.ExtendedMomentComparison)
    (hChaos : M.AttenuatedChaosExpansion hα hα₁ hβ hβ₁)
    (hG : M.IsonormalLaws) (hW : M.WienerIsometry) (hWick : M.WickExpansion hG)
    (hfixed : FixedCutoffUpper) : True := by
  fail_if_success have _ := M.theoremOneOne''''' hα hα₁ hβ hβ₁ hLaw hCompare hChaos hG hW hWick hLaw
  have _ := M.theoremOneOne''''' hα hα₁ hβ hβ₁ hLaw hCompare hChaos hG hW hWick hfixed
  trivial
