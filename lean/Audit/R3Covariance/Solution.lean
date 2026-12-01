import Mathlib
import SWEExactMomentsR3.Covariance



set_option autoImplicit false
open MeasureTheory Filter
open scoped RealInnerProductSpace Topology
namespace SWECompanionAudit.SWEExactMomentsR3.Covariance
variable {A B H : Type*} [MeasurableSpace A] [MeasurableSpace B]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {μ : Measure A} {ν : Measure B} [SFinite μ] [SFinite ν]

/-- Row integrability and a row bound imply integrability of the weighted square,
without assuming integrability of any two-variable weighted expression. -/
theorem weighted_left
    (K : A × B → ℝ) (hK : StronglyMeasurable K)
    (w : A → ℝ) (hw : StronglyMeasurable w) (hwi : Integrable w μ)
    (hw0 : ∀ x, 0 ≤ w x) (C : ℝ)
    (hrowi : ∀ᵐ x ∂μ, Integrable (fun y => K (x,y)) ν)
    (hrow : ∀ᵐ x ∂μ, (∫ y, |K (x,y)| ∂ν) ≤ C) :
    Integrable (fun z => |K z| * w z.1) (μ.prod ν) ∧
    (∫ z, |K z| * w z.1 ∂μ.prod ν) ≤ C * ∫ x, w x ∂μ := by
  exact _root_.SWEExactMomentsR3.Covariance.weighted_left K hK w hw hwi hw0 C hrowi hrow
/-- The signed Hilbert-valued Schur bound, with absolute integrability derived. -/
theorem schur_young
    (K : A × B → ℝ) (hK : StronglyMeasurable K)
    (C : ℝ)
    (hrowi : ∀ᵐ x ∂μ, Integrable (fun y => K (x,y)) ν)
    (hrow : ∀ᵐ x ∂μ, (∫ y, |K (x,y)| ∂ν) ≤ C)
    (hcoli : ∀ᵐ y ∂ν, Integrable (fun x => K (x,y)) μ)
    (hcol : ∀ᵐ y ∂ν, (∫ x, |K (x,y)| ∂μ) ≤ C)
    (f : A → H) (g : B → H)
    (hf : StronglyMeasurable f) (hg : StronglyMeasurable g)
    (hfi : Integrable (fun x => ‖f x‖ ^ 2) μ)
    (hgi : Integrable (fun y => ‖g y‖ ^ 2) ν) :
    Integrable (fun z => K z * inner ℝ (f z.1) (g z.2)) (μ.prod ν) ∧
    |∫ z, K z * inner ℝ (f z.1) (g z.2) ∂μ.prod ν| ≤
      C / 2 * ((∫ x, ‖f x‖ ^ 2 ∂μ) + ∫ y, ‖g y‖ ^ 2 ∂ν) := by
  exact _root_.SWEExactMomentsR3.Covariance.schur_young K hK C hrowi hrow hcoli hcol f g hf hg hfi hgi
/-- Optimized full L2 bound, including zero-energy inputs. -/
theorem schur_bound
    (K : A × B → ℝ) (hK : StronglyMeasurable K)
    (C : ℝ) (hC : 0 ≤ C)
    (hrowi : ∀ᵐ x ∂μ, Integrable (fun y => K (x,y)) ν)
    (hrow : ∀ᵐ x ∂μ, (∫ y, |K (x,y)| ∂ν) ≤ C)
    (hcoli : ∀ᵐ y ∂ν, Integrable (fun x => K (x,y)) μ)
    (hcol : ∀ᵐ y ∂ν, (∫ x, |K (x,y)| ∂μ) ≤ C)
    (f : A → H) (g : B → H)
    (hf : StronglyMeasurable f) (hg : StronglyMeasurable g)
    (hfi : Integrable (fun x => ‖f x‖ ^ 2) μ)
    (hgi : Integrable (fun y => ‖g y‖ ^ 2) ν) :
    Integrable (fun z => K z * inner ℝ (f z.1) (g z.2)) (μ.prod ν) ∧
    |∫ z, K z * inner ℝ (f z.1) (g z.2) ∂μ.prod ν| ≤
      C * Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) * Real.sqrt (∫ y, ‖g y‖ ^ 2 ∂ν) := by
  exact _root_.SWEExactMomentsR3.Covariance.schur_bound K hK C hC hrowi hrow hcoli hcol f g hf hg hfi hgi
/-- Covariance quadratic forms are continuous under ordinary L2 approximation,
quantitatively, without pointwise nonnegativity of the kernel. -/
theorem square_difference_bound
    (K : A × A → ℝ) (hK : StronglyMeasurable K)
    (C : ℝ) (hC : 0 ≤ C)
    (hrowi : ∀ᵐ x ∂μ, Integrable (fun y => K (x,y)) μ)
    (hrow : ∀ᵐ x ∂μ, (∫ y, |K (x,y)| ∂μ) ≤ C)
    (hcoli : ∀ᵐ y ∂μ, Integrable (fun x => K (x,y)) μ)
    (hcol : ∀ᵐ y ∂μ, (∫ x, |K (x,y)| ∂μ) ≤ C)
    (f g : A → H) (hf : StronglyMeasurable f) (hg : StronglyMeasurable g)
    (hfi : Integrable (fun x => ‖f x‖ ^ 2) μ)
    (hgi : Integrable (fun y => ‖g y‖ ^ 2) μ) :
    |(∫ z, K z * inner ℝ (f z.1) (f z.2) ∂μ.prod μ) -
      ∫ z, K z * inner ℝ (g z.1) (g z.2) ∂μ.prod μ| ≤
      C * (∫ x, ‖f x - g x‖ ^ 2 ∂μ) +
      2 * C * Real.sqrt (∫ x, ‖f x - g x‖ ^ 2 ∂μ) *
        Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ) := by
  exact _root_.SWEExactMomentsR3.Covariance.square_difference_bound K hK C hC hrowi hrow hcoli hcol f g hf hg hfi hgi
theorem square_tendsto
    (K : A × A → ℝ) (hK : StronglyMeasurable K)
    (C : ℝ) (hC : 0 ≤ C)
    (hrowi : ∀ᵐ x ∂μ, Integrable (fun y => K (x,y)) μ)
    (hrow : ∀ᵐ x ∂μ, (∫ y, |K (x,y)| ∂μ) ≤ C)
    (hcoli : ∀ᵐ y ∂μ, Integrable (fun x => K (x,y)) μ)
    (hcol : ∀ᵐ y ∂μ, (∫ x, |K (x,y)| ∂μ) ≤ C)
    (fseq : ℕ → A → H) (f : A → H)
    (hseq : ∀ n, StronglyMeasurable (fseq n)) (hf : StronglyMeasurable f)
    (hseqi : ∀ n, Integrable (fun x => ‖fseq n x‖ ^ 2) μ)
    (hfi : Integrable (fun x => ‖f x‖ ^ 2) μ)
    (hconv : Tendsto (fun n => ∫ x, ‖fseq n x - f x‖ ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z, K z * inner ℝ (fseq n z.1) (fseq n z.2) ∂μ.prod μ)
      atTop (𝓝 (∫ z, K z * inner ℝ (f z.1) (f z.2) ∂μ.prod μ)) := by
  exact _root_.SWEExactMomentsR3.Covariance.square_tendsto K hK C hC hrowi hrow hcoli hcol fseq f hseq hf hseqi hfi hconv
theorem square_nonneg_of_approx
    (K : A × A → ℝ) (hK : StronglyMeasurable K)
    (C : ℝ) (hC : 0 ≤ C)
    (hrowi : ∀ᵐ x ∂μ, Integrable (fun y => K (x,y)) μ)
    (hrow : ∀ᵐ x ∂μ, (∫ y, |K (x,y)| ∂μ) ≤ C)
    (hcoli : ∀ᵐ y ∂μ, Integrable (fun x => K (x,y)) μ)
    (hcol : ∀ᵐ y ∂μ, (∫ x, |K (x,y)| ∂μ) ≤ C)
    (fseq : ℕ → A → H) (f : A → H)
    (hseq : ∀ n, StronglyMeasurable (fseq n)) (hf : StronglyMeasurable f)
    (hseqi : ∀ n, Integrable (fun x => ‖fseq n x‖ ^ 2) μ)
    (hfi : Integrable (fun x => ‖f x‖ ^ 2) μ)
    (hconv : Tendsto (fun n => ∫ x, ‖fseq n x - f x‖ ^ 2 ∂μ) atTop (𝓝 0))
    (hpos : ∀ n, 0 ≤ ∫ z, K z * inner ℝ (fseq n z.1) (fseq n z.2) ∂μ.prod μ) :
    0 ≤ ∫ z, K z * inner ℝ (f z.1) (f z.2) ∂μ.prod μ := by
  exact _root_.SWEExactMomentsR3.Covariance.square_nonneg_of_approx K hK C hC hrowi hrow hcoli hcol fseq f hseq hf hseqi hfi hconv hpos
end SWECompanionAudit.SWEExactMomentsR3.Covariance
