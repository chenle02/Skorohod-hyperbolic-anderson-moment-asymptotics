import Mathlib
import SWEExactMomentsR4.Variational

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Finset Filter Metric Topology
open scoped ENNReal MeasureTheory BigOperators Topology
universe u_1 u_2

namespace SWECompanionAudit.SWEExactMomentsR4.Variational
variable {X I : Type*} [MeasurableSpace X]
def form (mu : Measure X) (g : X → ℝ) (kinetic : ℝ) (V : X → ℝ) : ℝ :=
  (∫ x, V x * (g x) ^ 2 ∂mu) - kinetic
end SWECompanionAudit.SWEExactMomentsR4.Variational

namespace SWECompanionAudit.SWEExactMomentsR4.Variational
variable {X I : Type*} [MeasurableSpace X]
def rayleigh (mu : Measure X) (g : I → X → ℝ) (kinetic : I → ℝ) (V : X → ℝ) : ℝ :=
  sSup (Set.range (fun i => form mu (g i) (kinetic i) V))
end SWECompanionAudit.SWEExactMomentsR4.Variational

/-- Original: SWEExactMomentsR4.Variational.form_integrable_le; SWEExactMomentsR4/Variational.lean:27. -/
theorem SWECompanionAudit.SWEExactMomentsR4.Variational.form_integrable_le :
  (∀ {X : Type u_1} [inst : MeasurableSpace X] (mu : MeasureTheory.Measure X) (g V : X → ℝ)
          (kinetic B : ℝ),
          MeasureTheory.MemLp g 2 mu →
            ∫ (x : X), g x ^ 2 ∂mu = 1 →
              MeasureTheory.AEStronglyMeasurable V mu →
                (∀ᵐ (x : X) ∂mu, |V x| ≤ B) →
                  MeasureTheory.Integrable (ε := ℝ) (fun x => V x * g x ^ 2) mu ∧
                    SWECompanionAudit.SWEExactMomentsR4.Variational.form mu g kinetic V ≤ B - kinetic) :=
  @_root_.SWEExactMomentsR4.Variational.form_integrable_le

/-- Original: SWEExactMomentsR4.Variational.forms_bddAbove; SWEExactMomentsR4/Variational.lean:43. -/
theorem SWECompanionAudit.SWEExactMomentsR4.Variational.forms_bddAbove :
  (∀ {X : Type u_1} {I : Type u_2} [inst : MeasurableSpace X] (mu : MeasureTheory.Measure X)
          (g : I → X → ℝ) (kinetic : I → ℝ) (V : X → ℝ) (B : ℝ),
          (∀ (i : I), MeasureTheory.MemLp (g i) 2 mu) →
            (∀ (i : I), ∫ (x : X), g i x ^ 2 ∂mu = 1) →
              (∀ (i : I), 0 ≤ kinetic i) →
                MeasureTheory.AEStronglyMeasurable V mu →
                  (∀ᵐ (x : X) ∂mu, |V x| ≤ B) →
                    BddAbove (α := ℝ)
                      (Set.range fun (i : I) => SWECompanionAudit.SWEExactMomentsR4.Variational.form mu (g i) (kinetic i) V)) :=
  @_root_.SWEExactMomentsR4.Variational.forms_bddAbove

/-- Original: SWEExactMomentsR4.Variational.rayleigh_le; SWEExactMomentsR4/Variational.lean:55. -/
theorem SWECompanionAudit.SWEExactMomentsR4.Variational.rayleigh_le :
  (∀ {X : Type u_1} {I : Type u_2} [inst : MeasurableSpace X] [Nonempty I]
          (mu : MeasureTheory.Measure X) (g : I → X → ℝ) (kinetic : I → ℝ) (V : X → ℝ) (B : ℝ),
          (∀ (i : I), MeasureTheory.MemLp (g i) 2 mu) →
            (∀ (i : I), ∫ (x : X), g i x ^ 2 ∂mu = 1) →
              (∀ (i : I), 0 ≤ kinetic i) →
                MeasureTheory.AEStronglyMeasurable V mu →
                  (∀ᵐ (x : X) ∂mu, |V x| ≤ B) → SWECompanionAudit.SWEExactMomentsR4.Variational.rayleigh mu g kinetic V ≤ B) :=
  @_root_.SWEExactMomentsR4.Variational.rayleigh_le

/-- Original: SWEExactMomentsR4.Variational.form_le_add_of_ae_sub_le; SWEExactMomentsR4/Variational.lean:67. -/
theorem SWECompanionAudit.SWEExactMomentsR4.Variational.form_le_add_of_ae_sub_le :
  (∀ {X : Type u_1} [inst : MeasurableSpace X] (mu : MeasureTheory.Measure X) (g V W : X → ℝ)
          (kinetic BV BW d : ℝ),
          MeasureTheory.MemLp g 2 mu →
            ∫ (x : X), g x ^ 2 ∂mu = 1 →
              MeasureTheory.AEStronglyMeasurable V mu →
                (∀ᵐ (x : X) ∂mu, |V x| ≤ BV) →
                  MeasureTheory.AEStronglyMeasurable W mu →
                    (∀ᵐ (x : X) ∂mu, |W x| ≤ BW) →
                      (∀ᵐ (x : X) ∂mu, V x - W x ≤ d) →
                        SWECompanionAudit.SWEExactMomentsR4.Variational.form mu g kinetic V ≤
                          SWECompanionAudit.SWEExactMomentsR4.Variational.form mu g kinetic W + d) :=
  @_root_.SWEExactMomentsR4.Variational.form_le_add_of_ae_sub_le

/-- Original: SWEExactMomentsR4.Variational.rayleigh_le_add_of_ae_sub_le; SWEExactMomentsR4/Variational.lean:90. -/
theorem SWECompanionAudit.SWEExactMomentsR4.Variational.rayleigh_le_add_of_ae_sub_le :
  (∀ {X : Type u_1} {I : Type u_2} [inst : MeasurableSpace X] [Nonempty I]
          (mu : MeasureTheory.Measure X) (g : I → X → ℝ) (kinetic : I → ℝ) (V W : X → ℝ) (BV BW d : ℝ),
          (∀ (i : I), MeasureTheory.MemLp (g i) 2 mu) →
            (∀ (i : I), ∫ (x : X), g i x ^ 2 ∂mu = 1) →
              (∀ (i : I), 0 ≤ kinetic i) →
                MeasureTheory.AEStronglyMeasurable V mu →
                  (∀ᵐ (x : X) ∂mu, |V x| ≤ BV) →
                    MeasureTheory.AEStronglyMeasurable W mu →
                      (∀ᵐ (x : X) ∂mu, |W x| ≤ BW) →
                        (∀ᵐ (x : X) ∂mu, V x - W x ≤ d) →
                          SWECompanionAudit.SWEExactMomentsR4.Variational.rayleigh mu g kinetic V ≤
                            SWECompanionAudit.SWEExactMomentsR4.Variational.rayleigh mu g kinetic W + d) :=
  @_root_.SWEExactMomentsR4.Variational.rayleigh_le_add_of_ae_sub_le

/-- Original: SWEExactMomentsR4.Variational.rayleigh_lipschitz; SWEExactMomentsR4/Variational.lean:107. -/
theorem SWECompanionAudit.SWEExactMomentsR4.Variational.rayleigh_lipschitz :
  (∀ {X : Type u_1} {I : Type u_2} [inst : MeasurableSpace X] [Nonempty I]
          (mu : MeasureTheory.Measure X) (g : I → X → ℝ) (kinetic : I → ℝ) (V W : X → ℝ) (BV BW d : ℝ),
          (∀ (i : I), MeasureTheory.MemLp (g i) 2 mu) →
            (∀ (i : I), ∫ (x : X), g i x ^ 2 ∂mu = 1) →
              (∀ (i : I), 0 ≤ kinetic i) →
                MeasureTheory.AEStronglyMeasurable V mu →
                  (∀ᵐ (x : X) ∂mu, |V x| ≤ BV) →
                    MeasureTheory.AEStronglyMeasurable W mu →
                      (∀ᵐ (x : X) ∂mu, |W x| ≤ BW) →
                        (∀ᵐ (x : X) ∂mu, |V x - W x| ≤ d) →
                          |SWECompanionAudit.SWEExactMomentsR4.Variational.rayleigh mu g kinetic V -
                                SWECompanionAudit.SWEExactMomentsR4.Variational.rayleigh mu g kinetic W| ≤
                            d) :=
  @_root_.SWEExactMomentsR4.Variational.rayleigh_lipschitz

/-- Original: SWEExactMomentsR4.Variational.rayleigh_nonneg; SWEExactMomentsR4/Variational.lean:124. -/
theorem SWECompanionAudit.SWEExactMomentsR4.Variational.rayleigh_nonneg :
  (∀ {X : Type u_1} {I : Type u_2} [inst : MeasurableSpace X] [Nonempty I]
          (mu : MeasureTheory.Measure X) (g : I → X → ℝ) (kinetic : I → ℝ) (V : X → ℝ) (B : ℝ),
          (∀ (i : I), MeasureTheory.MemLp (g i) 2 mu) →
            (∀ (i : I), ∫ (x : X), g i x ^ 2 ∂mu = 1) →
              (∀ (i : I), 0 ≤ kinetic i) →
                (∀ (epsilon : ℝ), 0 < epsilon → ∃ i, kinetic i ≤ epsilon) →
                  MeasureTheory.AEStronglyMeasurable V mu →
                    (∀ᵐ (x : X) ∂mu, |V x| ≤ B) →
                      (∀ᵐ (x : X) ∂mu, 0 ≤ V x) → 0 ≤ SWECompanionAudit.SWEExactMomentsR4.Variational.rayleigh mu g kinetic V) :=
  @_root_.SWEExactMomentsR4.Variational.rayleigh_nonneg

/-- Original: SWEExactMomentsR4.Variational.rayleigh_zero; SWEExactMomentsR4/Variational.lean:144. -/
theorem SWECompanionAudit.SWEExactMomentsR4.Variational.rayleigh_zero :
  (∀ {X : Type u_1} {I : Type u_2} [inst : MeasurableSpace X] [Nonempty I]
          (mu : MeasureTheory.Measure X) (g : I → X → ℝ) (kinetic : I → ℝ),
          (∀ (i : I), MeasureTheory.MemLp (g i) 2 mu) →
            (∀ (i : I), ∫ (x : X), g i x ^ 2 ∂mu = 1) →
              (∀ (i : I), 0 ≤ kinetic i) →
                (∀ (epsilon : ℝ), 0 < epsilon → ∃ i, kinetic i ≤ epsilon) →
                  (SWECompanionAudit.SWEExactMomentsR4.Variational.rayleigh mu g kinetic fun x => 0) = 0) :=
  @_root_.SWEExactMomentsR4.Variational.rayleigh_zero

/-- Original: SWEExactMomentsR4.Variational.sqrt_positive_part_lower; SWEExactMomentsR4/Variational.lean:159. -/
theorem SWECompanionAudit.SWEExactMomentsR4.Variational.sqrt_positive_part_lower :
  (∀ (x beta error : ℝ), 0 ≤ x → 0 ≤ error → x ≤ beta + error → √x - √error ≤ √(Max.max beta 0)) :=
  @_root_.SWEExactMomentsR4.Variational.sqrt_positive_part_lower

/-- Original: SWEExactMomentsR4.Variational.rayleigh_sqrt_lipschitz; SWEExactMomentsR4/Variational.lean:176. -/
theorem SWECompanionAudit.SWEExactMomentsR4.Variational.rayleigh_sqrt_lipschitz :
  (∀ {X : Type u_1} {I : Type u_2} [inst : MeasurableSpace X] [Nonempty I]
          (mu : MeasureTheory.Measure X) (g : I → X → ℝ) (kinetic : I → ℝ) (V W : X → ℝ) (BV BW d : ℝ),
          0 ≤ d →
            (∀ (i : I), MeasureTheory.MemLp (g i) 2 mu) →
              (∀ (i : I), ∫ (x : X), g i x ^ 2 ∂mu = 1) →
                (∀ (i : I), 0 ≤ kinetic i) →
                  (∀ (epsilon : ℝ), 0 < epsilon → ∃ i, kinetic i ≤ epsilon) →
                    MeasureTheory.AEStronglyMeasurable V mu →
                      (∀ᵐ (x : X) ∂mu, |V x| ≤ BV) →
                        (∀ᵐ (x : X) ∂mu, 0 ≤ V x) →
                          MeasureTheory.AEStronglyMeasurable W mu →
                            (∀ᵐ (x : X) ∂mu, |W x| ≤ BW) →
                              (∀ᵐ (x : X) ∂mu, 0 ≤ W x) →
                                (∀ᵐ (x : X) ∂mu, |V x - W x| ≤ d) →
                                  |√(SWECompanionAudit.SWEExactMomentsR4.Variational.rayleigh mu g kinetic V) -
                                        √(SWECompanionAudit.SWEExactMomentsR4.Variational.rayleigh mu g kinetic W)| ≤
                                    √d) :=
  @_root_.SWEExactMomentsR4.Variational.rayleigh_sqrt_lipschitz
