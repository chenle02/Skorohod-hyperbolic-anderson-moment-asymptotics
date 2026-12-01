module

public import SWEExactMomentsR4.SpatialRayleigh
public import SWEExactMomentsR5.FeaturePotential
import Mathlib.Tactic

@[expose] public section
set_option autoImplicit false

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace SWEColored

/-- Hypothesis A for a bounded nonnegative potential on the unit time interval. -/
structure PotentialHypA (V : UnitTime → ℝ → ℝ) : Prop where
  measurable : Measurable (fun z : UnitTime × ℝ => V z.1 z.2)
  nonneg : ∀ t x, 0 ≤ V t x
  bounded : ∃ B > 0, ∀ t x, V t x ≤ B
  smoothSpace : ∀ t, ContDiff ℝ ∞ (V t)
  modulus : ∃ w : ℝ → ℝ, MonotoneOn w (Icc 0 1) ∧ (∀ h ∈ Icc 0 1, 0 ≤ w h) ∧
    w 0 = 0 ∧ Tendsto w (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
    ∀ t s x, |V t x - V s x| ≤ w |(t : ℝ) - (s : ℝ)|

/-- The modulus in Hypothesis A controls the integrand defining Φ. -/
theorem PotentialHypA.phi_integrable {V : UnitTime → ℝ → ℝ} (hA : PotentialHypA V) :
    Integrable (fun t => Real.sqrt (spatialLambda (V t)))
      ((volume : Measure ℝ).comap Subtype.val) := by
  obtain ⟨B, _, hB⟩ := hA.bounded
  obtain ⟨w, _, _, hw0, hw, hdiff⟩ := hA.modulus
  refine spatialPhi_integrable V B (fun t => (hA.smoothSpace t).continuous.measurable)
    (fun t x => by simpa only [abs_of_nonneg (hA.nonneg t x)] using hB t x) ?_
  intro t₀ ε hε
  have he : ∀ᶠ h in 𝓝[>] (0 : ℝ), w h < ε :=
    hw.eventually (gt_mem_nhds hε)
  rw [eventually_nhdsWithin_iff] at he
  obtain ⟨δ, hδ, hclose⟩ := Metric.eventually_nhds_iff.1 he
  refine ⟨δ, hδ, fun t ht x => (hdiff t t₀ x).trans ?_⟩
  have ht' : |(t : ℝ) - (t₀ : ℝ)| < δ := by
    change dist (t : ℝ) (t₀ : ℝ) < δ at ht
    rwa [Real.dist_eq] at ht
  rcases eq_or_lt_of_le (abs_nonneg ((t : ℝ) - (t₀ : ℝ))) with hzero | hpos
  · rw [← hzero, hw0]
    exact hε.le
  · exact (hclose (by simpa only [Real.dist_eq, sub_zero, abs_abs] using ht') hpos).le

/-- The feature potential restricted to the unit time interval. -/
noncomputable def unitFeaturePotential (α β : ℝ) (f : PositiveControl)
    (t : UnitTime) (x : ℝ) : ℝ :=
  featurePotential α β f (⟨t.val, t.property.1⟩, x)

/-- The zero control belongs to the original smooth compactly supported class. -/
def zeroControl : PositiveControl :=
  ⟨fun _ => 0, contDiff_const, by simp [HasCompactSupport, tsupport, Function.support],
    by simp [tsupport, Function.support], by simp⟩

/-- The single-control objective in (1.12). Its regularity proof is supplied
by Lemma 7.1 when assembling the moment theorem. -/
noncomputable def controlObjective (α β : ℝ) (f : PositiveControl)
    (_hA : PotentialHypA (unitFeaturePotential α β f)) : ℝ :=
  spatialPhi (unitFeaturePotential α β f) - ‖controlToLp α β f‖ ^ 2 / 2

/-- The zero control has zero growth functional and zero cost. -/
theorem controlObjective_zero (α β : ℝ)
    (hA : PotentialHypA (unitFeaturePotential α β zeroControl)) :
    controlObjective α β zeroControl hA = 0 := by
  have hV : unitFeaturePotential α β zeroControl = fun _ _ => 0 := by
    funext t x
    simp [unitFeaturePotential, featurePotential, controlValue, zeroControl]
  have hLambda : spatialLambda (fun _ : ℝ => 0) = 0 :=
    le_antisymm
      (spatialLambda_le _ 0 measurable_const (by simp))
      (spatialLambda_nonneg _ 0 measurable_const (by simp) (by simp))
  have hcost : ‖controlToLp α β zeroControl‖ ^ 2 = 0 := by
    rw [controlToLp_norm_sq]
    simp [controlValue, zeroControl]
  simp [controlObjective, spatialPhi, hV, hLambda, hcost]

/-- The original control class yields a nonempty objective range. -/
theorem controlObjective_range_nonempty (α β : ℝ)
    (hA : ∀ f, PotentialHypA (unitFeaturePotential α β f)) :
    (Set.range fun f => controlObjective α β f (hA f)).Nonempty :=
  ⟨controlObjective α β zeroControl (hA zeroControl), ⟨zeroControl, rfl⟩⟩

/-- The constant in (1.12), with boundedness above of the actual objective
range supplied before taking the real supremum. -/
noncomputable def variationalConstant (α β : ℝ)
    (hA : ∀ f, PotentialHypA (unitFeaturePotential α β f))
    (_hbounded : BddAbove (Set.range fun f => controlObjective α β f (hA f))) : ℝ :=
  sSup (Set.range fun f => controlObjective α β f (hA f))

theorem controlObjective_le_variationalConstant (α β : ℝ)
    (hA : ∀ f, PotentialHypA (unitFeaturePotential α β f))
    (hbounded : BddAbove (Set.range fun f => controlObjective α β f (hA f)))
    (f : PositiveControl) :
    controlObjective α β f (hA f) ≤ variationalConstant α β hA hbounded :=
  le_csSup hbounded (Set.mem_range_self f)

theorem variationalConstant_le (α β : ℝ)
    (hA : ∀ f, PotentialHypA (unitFeaturePotential α β f))
    (hbounded : BddAbove (Set.range fun f => controlObjective α β f (hA f)))
    {C : ℝ} (hC : ∀ f, controlObjective α β f (hA f) ≤ C) :
    variationalConstant α β hA hbounded ≤ C :=
  csSup_le (controlObjective_range_nonempty α β hA) (by
    rintro _ ⟨f, rfl⟩
    exact hC f)

/-- The zero test forces the concrete variational constant to be nonnegative. -/
theorem variationalConstant_nonneg (α β : ℝ)
    (hA : ∀ f, PotentialHypA (unitFeaturePotential α β f))
    (hbounded : BddAbove (Set.range fun f => controlObjective α β f (hA f))) :
    0 ≤ variationalConstant α β hA hbounded := by
  simpa only [controlObjective_zero] using
    (controlObjective_le_variationalConstant α β hA hbounded zeroControl)

end SWEColored
