import Mathlib
import SWEExactMomentsR3.Modification


set_option autoImplicit false
open MeasureTheory Filter
open scoped Topology ENNReal
namespace SWECompanionAudit.SWEExactMomentsR3.Modification
variable {T Ω : Type*} [MeasurableSpace T] [MeasurableSpace Ω] {μ : Measure Ω}

/-- Summable squared errors imply almost-everywhere convergence, on any measure
space. The ENNReal premise cannot be satisfied by a totalized divergent integral. -/
theorem ae_tendsto_of_sq_lintegral
    (v : ℕ → Ω → ℝ) (u : Ω → ℝ)
    (hv : ∀ n, Measurable (v n)) (hu : Measurable u)
    (hsum : (∑' n, ∫⁻ ω, ENNReal.ofReal (‖v n ω - u ω‖ ^ 2) ∂μ) ≠ ∞) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => v n ω) atTop (𝓝 (u ω)) := by
  exact _root_.SWEExactMomentsR3.Modification.ae_tendsto_of_sq_lintegral v u hv hu hsum
/-- One global pointwise limit, explicitly zero at nonconvergent points. -/
noncomputable def zeroLimit (v : ℕ → T → ℝ) (t : T) : ℝ := by
  classical
  exact if ∃ c : ℝ, Tendsto (fun n => v n t) atTop (𝓝 c)
    then limUnder atTop (fun n => v n t) else 0

/-- The fallback limit is measurable even where the sequence does not converge. -/
theorem measurable_zeroLimit (v : ℕ → T → ℝ) (hv : ∀ n, Measurable (v n)) :
    Measurable (zeroLimit v) := by
  exact _root_.SWEExactMomentsR3.Modification.measurable_zeroLimit v hv
/-- Summable squared errors construct a jointly measurable modification.
The almost-everywhere quantifier remains inside each fixed parameter. -/
theorem zeroLimit_modification
    (v : ℕ → T × Ω → ℝ) (u : T → Ω → ℝ)
    (hv : ∀ n, Measurable (v n)) (hu : ∀ t, Measurable (u t))
    (hsum : ∀ t, (∑' n, ∫⁻ ω, ENNReal.ofReal (‖v n (t,ω) - u t ω‖ ^ 2) ∂μ) ≠ ∞) :
    Measurable (zeroLimit v) ∧ ∀ t, (fun ω => zeroLimit v (t,ω)) =ᵐ[μ] u t := by
  exact _root_.SWEExactMomentsR3.Modification.zeroLimit_modification v u hv hu hsum
/-- Real L2 input interface; integrability is explicit before using real integrals. -/
theorem zeroLimit_modification_L2
    (v : ℕ → T × Ω → ℝ) (u : T → Ω → ℝ)
    (hv : ∀ n, Measurable (v n)) (hu : ∀ t, Measurable (u t))
    (hint : ∀ t n, Integrable (fun ω => ‖v n (t,ω) - u t ω‖ ^ 2) μ)
    (hsum : ∀ t, Summable (fun n => ∫ ω, ‖v n (t,ω) - u t ω‖ ^ 2 ∂μ)) :
    Measurable (zeroLimit v) ∧ ∀ t, (fun ω => zeroLimit v (t,ω)) =ᵐ[μ] u t := by
  exact _root_.SWEExactMomentsR3.Modification.zeroLimit_modification_L2 v u hv hu hint hsum
/-- Countable-index measurable grids give jointly measurable approximants. -/
theorem measurable_countable_grid {I : Type*} [MeasurableSpace I]
    [Countable I] [MeasurableSingletonClass I]
    (q : T → I) (hq : Measurable q) (X : I → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) :
    Measurable (fun p : T × Ω => X (q p.1) p.2) := by
  exact _root_.SWEExactMomentsR3.Modification.measurable_countable_grid q hq X hX
/-- Actual grid-to-joint-version consumer, with summable L2 approximation error. -/
theorem countable_grid_modification {I : Type*} [MeasurableSpace I]
    [Countable I] [MeasurableSingletonClass I]
    (q : ℕ → T → I) (hq : ∀ n, Measurable (q n))
    (X : I → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (u : T → Ω → ℝ) (hu : ∀ t, Measurable (u t))
    (hint : ∀ t n, Integrable (fun ω => ‖X (q n t) ω - u t ω‖ ^ 2) μ)
    (hsum : ∀ t, Summable (fun n => ∫ ω, ‖X (q n t) ω - u t ω‖ ^ 2 ∂μ)) :
    Measurable (zeroLimit (fun n (p : T × Ω) => X (q n p.1) p.2)) ∧
    ∀ t, (fun ω => zeroLimit (fun n (p : T × Ω) => X (q n p.1) p.2) (t,ω)) =ᵐ[μ] u t := by
  exact _root_.SWEExactMomentsR3.Modification.countable_grid_modification q hq X hX u hu hint hsum
/-- A continuous map on a space with a dense sequence admits Borel countable
selectors with any prescribed positive error, globally in the parameter. -/
theorem measurable_dense_selector [TopologicalSpace T] [OpensMeasurableSpace T]
    {E : Type*} [NormedAddCommGroup E]
    (F : T → E) (hF : Continuous F) (d : ℕ → T) (hd : DenseRange d)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ q : T → ℕ, Measurable q ∧ ∀ t, ‖F (d (q t)) - F t‖ < ε := by
  exact _root_.SWEExactMomentsR3.Modification.measurable_dense_selector F hF d hd ε hε
/-- A process continuous as an L2-valued map on a parameter space with a dense
sequence has a jointly measurable modification, with equality AE at each parameter. -/
theorem continuous_L2_modification [TopologicalSpace T] [OpensMeasurableSpace T]
    (u : T → Ω → ℝ) (hu : ∀ t, Measurable (u t))
    (hL2 : ∀ t, MemLp (u t) 2 μ)
    (hc : Continuous (fun t => (hL2 t).toLp (u t)))
    (d : ℕ → T) (hd : DenseRange d) :
    ∃ U : T × Ω → ℝ, Measurable U ∧ ∀ t, (fun ω => U (t,ω)) =ᵐ[μ] u t := by
  exact _root_.SWEExactMomentsR3.Modification.continuous_L2_modification u hu hL2 hc d hd
end SWECompanionAudit.SWEExactMomentsR3.Modification
