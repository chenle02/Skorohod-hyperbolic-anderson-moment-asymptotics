module

public import SWEExactMomentsR6.DeterministicWaveConeDerivatives
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic

/-!
Unqualified numbered references are to the deterministic wave note, arXiv:2611.38873v1.
-/

@[expose] public section
set_option autoImplicit false

open MeasureTheory Set Filter SWER6Amplitude
open scoped Topology

namespace SWEColored

/-- On the closed unit time interval, (3.3) gives the spatial derivative
of the frozen solution and its time derivative within that interval. -/
theorem frozenWaveSolution_firstDerivatives {m : ℕ} (hm : 0 < m) {R B : ℝ}
    (hR : 0 < R) (hB : 0 ≤ B) {w : ℝ → ℝ} (hw : 0 ≤ w (1/(m : ℝ)))
    {V : UnitTime → ℝ → ℝ}
    (hV : Measurable (fun q : UnitTime × ℝ => V q.1 q.2))
    (hV0 : ∀ t x, 0 ≤ V t x) (hVB : ∀ t x, V t x ≤ B)
    (hVc : ∀ t, Continuous (V t)) (t : UnitTime) (x : ℝ) :
    let H := frozenWaveSource m hm w V R
    let χ' := deriv (waveCutoffProfile R)
    HasDerivAt (frozenWaveSolution m hm w V R t)
      ((χ' (x+R*t.val)+χ' (x-R*t.val))/2 +
        R/2*(waveConeEdge R H t.val x - waveConeEdge (-R) H t.val x)) x ∧
    HasDerivWithinAt (fun s => extendUnitPotential (frozenWaveSolution m hm w V R) (s,x))
      ((χ' (x+R*t.val)*R+χ' (x-R*t.val)*(-R))/2 +
        R/2*(R*(waveConeEdge R H t.val x + waveConeEdge (-R) H t.val x)))
      (Icc 0 1) t.val := by
  dsimp only
  obtain ⟨hx, ht⟩ := frozenWaveAmbient_firstDerivatives hm hR hB hw hV hV0 hVB hVc t.val x
  have he (s : UnitTime) (y : ℝ) :=
    frozenWaveAmbient_eq_solution hm hR hB hw hV hV0 hVB s y
  constructor
  · rw [← funext (he t)]
    exact hx
  · apply ht.hasDerivWithinAt.congr_of_mem _ t.property
    intro s hs
    rw [he ⟨s,hs⟩ x]
    simp only [extendUnitPotential, dite_eq_left hs]

private theorem measurable_edgeSpatialIntegrand {H : ℝ → ℝ → ℝ}
    (hH : Measurable (fun q : ℝ × ℝ => H q.1 q.2)) (c t x : ℝ) :
    Measurable (fun s : ℝ => if s < t then H s (x+c*(t-s)) else 0) :=
  Measurable.ite (measurableSet_lt measurable_id measurable_const)
    (hH.comp (by fun_prop : Measurable (fun s : ℝ => (s,x+c*(t-s))))) measurable_const

/-- The spatial derivative of an edge integral is the edge integral of
the spatial derivative of the source. -/
theorem hasDerivAt_waveConeEdge_space {H Hx : ℝ → ℝ → ℝ} {B C : ℝ}
    (hH : Measurable (fun q : ℝ × ℝ => H q.1 q.2)) (hB : ∀ s y, ‖H s y‖ ≤ B)
    (hHx : Measurable (fun q : ℝ × ℝ => Hx q.1 q.2)) (hC : ∀ s y, ‖Hx s y‖ ≤ C)
    (hD : ∀ s y, HasDerivAt (H s) (Hx s y) y) (c t x : ℝ) :
    HasDerivAt (waveConeEdge c H t) (waveConeEdge c Hx t x) x := by
  let F (y s : ℝ) := if s < t then H s (y+c*(t-s)) else 0
  let G (y s : ℝ) := if s < t then Hx s (y+c*(t-s)) else 0
  have hdiff (s y : ℝ) : HasDerivAt (fun z => F z s) (G y s) y := by
    by_cases hs : s < t
    · have hd := (hD s (y+c*(t-s))).comp y ((hasDerivAt_id y).add_const (c*(t-s)))
      simpa only [F, G, ite_eq_left hs, Function.comp_def, id_eq, mul_one] using hd
    · simpa only [F, G, ite_eq_right hs] using hasDerivAt_const y (0 : ℝ)
  have hC0 := (norm_nonneg (Hx 0 0)).trans (hC 0 0)
  have hbound (s y : ℝ) : ‖G y s‖ ≤ C := by
    by_cases hs : s < t
    · exact (show ‖(if s < t then Hx s (y+c*(t-s)) else 0)‖ ≤ C by
        rw [ite_eq_left hs]
        exact hC _ _)
    · simp only [G, ite_eq_right hs, norm_zero]
      exact hC0
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ) univ_mem
    (Eventually.of_forall fun y => (measurable_edgeSpatialIntegrand hH c t y).aestronglyMeasurable)
    (integrable_waveConeEdge hH hB c t x)
    (measurable_edgeSpatialIntegrand hHx c t x).aestronglyMeasurable
    (Eventually.of_forall fun s y _ => hbound s y)
    (integrableOn_const (C := C) (hs := measure_Icc_lt_top.ne))
    (Eventually.of_forall fun s y _ => hdiff s y)).2

end SWEColored
