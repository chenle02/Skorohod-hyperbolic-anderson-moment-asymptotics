module

public import SWEExactMomentsR6.ChainDeletion
public import SWEExactMomentsR6.DeterministicWaveSeries
import Mathlib.Tactic

/-!
Unqualified numbered references are to the deterministic wave note, arXiv:2611.38873v1.
-/

@[expose] public section
set_option autoImplicit false

open MeasureTheory Set SWER6Amplitude

namespace SWEColored

/-- The product box containing the backward cone of the observation. -/
def waveEndpointBox (R t x : ℝ) : Set (ℝ × ℝ) :=
  Icc 0 t ×ˢ Icc (x-R*t) (x+R*t)

private theorem measurableSet_waveEndpointBox (R t x : ℝ) :
    MeasurableSet (waveEndpointBox R t x) :=
  measurableSet_Icc.prod measurableSet_Icc

/-- The support box of the ordered Duhamel kernel, as in Remark 2.1. -/
theorem orderedWaveKernel_mem_endpointBox {n : ℕ} {R t x : ℝ} (hR : 0 < R)
    {points : Fin n → ℝ × ℝ} (h : orderedWaveKernel R points (t,x) ≠ 0) (i : Fin n) :
    points i ∈ waveEndpointBox R t x := by
  obtain ⟨hpos, hlt, hcone⟩ := orderedWaveKernel_backwardCone hR h i
  have hgap : R * (t - (points i).1) ≤ R*t :=
    mul_le_mul_of_nonneg_left (sub_le_self _ hpos.le) hR.le
  have hspace := abs_lt.mp (hcone.trans_le hgap)
  exact ⟨⟨hpos.le, hlt.le⟩, ⟨by linarith [hspace.2], by linarith [hspace.1]⟩⟩

private theorem orderedChainMeasure_restrict_endpointBox {R t x : ℝ}
    (ht : t ≤ 1) (n : ℕ) :
    (orderedChainMeasure (Icc 0 1) n).restrict (univ.pi fun _ => waveEndpointBox R t x) =
      Measure.pi (fun _ : Fin n =>
        ((volume : Measure ℝ).restrict (Icc 0 t)).prod
          ((volume : Measure ℝ).restrict (Icc (x-R*t) (x+R*t)))) := by
  unfold orderedChainMeasure waveEndpointBox
  rw [Measure.restrict_pi_pi]
  congr 1
  funext i
  rw [← Measure.prod_restrict, Measure.restrict_restrict measurableSet_Icc,
    inter_eq_left.mpr (Icc_subset_Icc_right ht)]

/-- Each coefficient in the original endpoint series can be integrated
over the observation box. At (1,0) this is (2.3). -/
theorem deterministicWaveCoefficient_localized {R : ℝ} (hR : 0 < R)
    (V : UnitTime → ℝ → ℝ) (n : ℕ) (t : UnitTime) (x : ℝ) :
    deterministicWaveCoefficient R V n t x =
      ∫ points, orderedWaveKernel R points (t.val, x) *
        ∏ j : Fin n, extendUnitPotential V (points j) ∂
        Measure.pi (fun _ : Fin n =>
          ((volume : Measure ℝ).restrict (Icc 0 t.val)).prod
            ((volume : Measure ℝ).restrict (Icc (x-R*t.val) (x+R*t.val)))) := by
  rw [deterministicWaveCoefficient, ← orderedChainMeasure_restrict_endpointBox t.property.2 n]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro points hp
  have hz : orderedWaveKernel R points (t.val,x) = 0 := by
    by_contra h
    exact hp (mem_univ_pi.mpr (orderedWaveKernel_mem_endpointBox hR h))
  rw [hz, zero_mul]

/-- Bounded measurable potentials give genuine integrals after restricting
each space-time coordinate to the observation box. -/
theorem deterministicWaveCoefficient_localized_integrable {R : ℝ} (hR : 0 < R)
    (V : UnitTime → ℝ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hV : Measurable (fun q : UnitTime × ℝ => V q.1 q.2))
    (hVB : ∀ s y, |V s y| ≤ B) (n : ℕ) (t : UnitTime) (x : ℝ) :
    Integrable (fun points => orderedWaveKernel R points (t.val,x) *
      ∏ j : Fin n, extendUnitPotential V (points j))
      (Measure.pi (fun _ : Fin n =>
        ((volume : Measure ℝ).restrict (Icc 0 t.val)).prod
          ((volume : Measure ℝ).restrict (Icc (x-R*t.val) (x+R*t.val))))) := by
  rw [← orderedChainMeasure_restrict_endpointBox t.property.2 n]
  exact (deterministicWaveCoefficient_bound hR V B hB hV hVB n t x).1.mono_measure
    Measure.restrict_le_self

/-- The endpoint series is the Picard series over the observation box,
including the constant initial term. -/
theorem deterministicWaveEndpoint_localized {R : ℝ} (hR : 0 < R)
    (V : UnitTime → ℝ → ℝ) (t : UnitTime) (x : ℝ) :
    deterministicWaveEndpoint R V t x =
      1 + ∑' n : ℕ, R ^ (2*(n+1)) *
        (∫ points, orderedWaveKernel R points (t.val,x) *
          ∏ j : Fin (n+1), extendUnitPotential V (points j) ∂
          Measure.pi (fun _ : Fin (n+1) =>
            ((volume : Measure ℝ).restrict (Icc 0 t.val)).prod
              ((volume : Measure ℝ).restrict (Icc (x-R*t.val) (x+R*t.val))))) := by
  unfold deterministicWaveEndpoint
  simp_rw [deterministicWaveCoefficient_localized hR]

/-- The endpoint only depends on the values of the potential in the
observation box. The equality is termwise before summation. -/
theorem deterministicWaveEndpoint_congr_on_box {R : ℝ} (hR : 0 < R)
    {V W : UnitTime → ℝ → ℝ} (t : UnitTime) (x : ℝ)
    (hVW : ∀ (s : UnitTime) (y : ℝ), (s.val,y) ∈ waveEndpointBox R t.val x → V s y = W s y) :
    deterministicWaveEndpoint R V t x = deterministicWaveEndpoint R W t x := by
  have hcoeff (n : ℕ) : deterministicWaveCoefficient R V n t x =
      deterministicWaveCoefficient R W n t x := by
    unfold deterministicWaveCoefficient
    apply integral_congr_ae
    filter_upwards with points
    by_cases hn : orderedWaveKernel R points (t.val,x) = 0
    · simp [hn]
    · congr 1
      apply Finset.prod_congr rfl
      intro i _
      have hb := orderedWaveKernel_mem_endpointBox hR hn i
      have hs : (points i).1 ∈ Icc (0 : ℝ) 1 := ⟨hb.1.1, hb.1.2.trans t.property.2⟩
      simp only [extendUnitPotential, dite_eq_left hs]
      exact hVW ⟨(points i).1,hs⟩ (points i).2 hb
  simp_rw [deterministicWaveEndpoint, hcoeff]

end SWEColored
