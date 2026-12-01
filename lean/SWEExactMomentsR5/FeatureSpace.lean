module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Measure.Comap
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section
set_option autoImplicit false

open MeasureTheory
open scoped ENNReal

namespace SWEColored

/-- A feature index consists of a positive scale and a translation in each
of the two coordinates. The first pair is temporal and the second spatial. -/
abbrev FeatureIndex := (Set.Ioi (0 : ℝ) × ℝ) × (Set.Ioi (0 : ℝ) × ℝ)

/-- Product Lebesgue measure in the open feature coordinates. -/
noncomputable def featureVolume : Measure FeatureIndex :=
  let positiveVolume : Measure (Set.Ioi (0 : ℝ)) :=
    (volume : Measure ℝ).comap Subtype.val
  let coordinateVolume := positiveVolume.prod (volume : Measure ℝ)
  coordinateVolume.prod coordinateVolume

/-- The real Riesz scale weight on the positive half-line. -/
noncomputable def scaleWeight (ρ : ℝ) (a : Set.Ioi (0 : ℝ)) : ℝ :=
  (a : ℝ) ^ (ρ / 2 - 1) / Real.Gamma (ρ / 2)

/-- The weighted feature measure, with spatial exponent α and temporal
exponent β. -/
noncomputable def featureMeasure (α β : ℝ) : Measure FeatureIndex :=
  featureVolume.withDensity fun e =>
    ENNReal.ofReal (scaleWeight β e.1.1 * scaleWeight α e.2.1)

/-- Real square-integrable feature controls modulo almost-everywhere equality. -/
noncomputable abbrev FeatureSpace (α β : ℝ) := Lp ℝ 2 (featureMeasure α β)

end SWEColored
