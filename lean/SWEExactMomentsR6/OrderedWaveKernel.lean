module

public import SWEExactMomentsR6.AmplitudeScaling
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

@[expose] public section
set_option autoImplicit false

open MeasureTheory Set
open scoped BigOperators

namespace SWEColored

open SWER6Amplitude

/-- At positive wave speed the cone density is nonnegative. -/
theorem waveKernel_nonneg {R : ℝ} (hR : 0 < R) (t x : ℝ) :
    0 ≤ waveKernel R t x := by
  unfold waveKernel
  split <;> positivity

/-- The cone density is jointly measurable in time and displacement. -/
theorem measurable_waveKernel (R : ℝ) :
    Measurable (fun z : ℝ × ℝ => waveKernel R z.1 z.2) := by
  unfold waveKernel
  exact Measurable.ite (measurableSet_lt (continuous_abs.measurable.comp measurable_snd) (measurable_const.mul measurable_fst))
    measurable_const measurable_const

/-- Spatial integration of one wave-cone step gives its nonnegative time gap. -/
theorem waveKernel_integral_space {R t : ℝ} (hR : 0 < R) (ht : 0 ≤ t) (x : ℝ) :
    (∫ y : ℝ, waveKernel R t (x - y)) = t := by
  have he : (fun y : ℝ => waveKernel R t (x - y)) =
      (Set.Ioo (x - R * t) (x + R * t)).indicator (fun _ => 1 / (2 * R)) := by
    funext y
    have hset : |x - y| < R * t ↔ y ∈ Set.Ioo (x - R * t) (x + R * t) := by
      rw [abs_lt]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    simp only [waveKernel, hset, Set.indicator_apply]
  rw [he, integral_indicator_const _ measurableSet_Ioo, Measure.real, Real.volume_Ioo]
  have hlength : x + R * t - (x - R * t) = 2 * R * t := by ring
  rw [hlength, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  field_simp

/-- An ordered wave chain has nonnegative weight at positive wave speed. -/
theorem orderedWaveKernel_nonneg {n : ℕ} {R : ℝ} (hR : 0 < R)
    (points : Fin n → ℝ × ℝ) (endpoint : ℝ × ℝ) :
    0 ≤ orderedWaveKernel R points endpoint := by
  simp only [orderedWaveKernel]
  split
  · exact Finset.prod_nonneg fun _ _ => waveKernel_nonneg hR _ _
  · exact le_rfl

/-- The ordered kernel is jointly measurable in all chain points and the endpoint. -/
theorem measurable_orderedWaveKernel (n : ℕ) (R : ℝ) :
    Measurable (fun z : (Fin n → ℝ × ℝ) × (ℝ × ℝ) =>
      orderedWaveKernel R z.1 z.2) := by
  let next (z : (Fin n → ℝ × ℝ) × (ℝ × ℝ)) :=
    Fin.snoc (α := fun _ => ℝ × ℝ) z.1 z.2
  have hpoints (i : Fin n) :
      Measurable (fun z : (Fin n → ℝ × ℝ) × (ℝ × ℝ) => z.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  have hnext (i : Fin (n + 1)) : Measurable (fun z => next z i) := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [next, Fin.snoc_last] using
        (measurable_snd : Measurable (Prod.snd : (Fin n → ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ))
    · simpa only [next, Fin.snoc_castSucc] using hpoints j
  have hzero : Measurable (fun _ : (Fin n → ℝ × ℝ) × (ℝ × ℝ) => (0 : ℝ)) :=
    measurable_const
  have horder : MeasurableSet {z : (Fin n → ℝ × ℝ) × (ℝ × ℝ) |
      ∀ i : Fin n, 0 < (z.1 i).1 ∧ (z.1 i).1 < (next z i.succ).1} := by
    convert MeasurableSet.iInter (fun i : Fin n =>
      (measurableSet_lt hzero (hpoints i).fst).inter
      (measurableSet_lt (hpoints i).fst (hnext i.succ).fst)) using 1
    ext z
    simp
  unfold orderedWaveKernel
  refine Measurable.ite horder (Finset.measurable_prod _ fun i _ => ?_) measurable_const
  have htime : Measurable (fun z => (next z i.succ).1 - (z.1 i).1) :=
    (hnext i.succ).fst.sub (hpoints i).fst
  have hspace : Measurable (fun z => (next z i.succ).2 - (z.1 i).2) :=
    (hnext i.succ).snd.sub (hpoints i).snd
  exact (measurable_waveKernel R).comp (htime.prodMk hspace)

/-- Removing the last point of the chain leaves the prefix ending at that
point and one wave-cone factor leading to the observation. -/
theorem orderedWaveKernel_succ {n : ℕ} (R : ℝ)
    (points : Fin (n + 1) → ℝ × ℝ) (endpoint : ℝ × ℝ) :
    orderedWaveKernel R points endpoint =
      if 0 < (points (Fin.last n)).1 ∧ (points (Fin.last n)).1 < endpoint.1 then
        orderedWaveKernel R (Fin.init points) (points (Fin.last n)) *
          waveKernel R (endpoint.1 - (points (Fin.last n)).1)
            (endpoint.2 - (points (Fin.last n)).2)
      else 0 := by
  classical
  let q := Fin.snoc (α := fun _ => ℝ × ℝ) points endpoint
  have hnext (i : Fin n) : q i.castSucc.succ = points i.succ := by
    simp only [q, Fin.succ_castSucc, Fin.snoc_castSucc]
  have hlast : q (Fin.last n).succ = endpoint := by
    simp only [q, Fin.succ_last, Fin.snoc_last]
  let valid (i : Fin (n + 1)) : Prop := 0 < (points i).1 ∧ (points i).1 < (q i.succ).1
  have ho : (∀ i, valid i) ↔ (∀ i : Fin n, valid i.castSucc) ∧ valid (Fin.last n) := by
    constructor
    · exact fun h => ⟨fun i => h i.castSucc, h (Fin.last n)⟩
    · exact fun h i => Fin.lastCases h.2 h.1 i
  let step (i : Fin (n + 1)) : ℝ :=
    waveKernel R ((q i.succ).1 - (points i).1) ((q i.succ).2 - (points i).2)
  change (if ∀ i, valid i then ∏ i, step i else 0) = _
  rw [Fin.prod_univ_castSucc]
  have hprefix : orderedWaveKernel R (Fin.init points) (points (Fin.last n)) =
      if ∀ i : Fin n, valid i.castSucc then ∏ i : Fin n, step i.castSucc else 0 := by
    unfold orderedWaveKernel
    simp only [Fin.snoc_init_self, valid, step, hnext, Fin.init]
  have hvalidLast : valid (Fin.last n) ↔
      0 < (points (Fin.last n)).1 ∧ (points (Fin.last n)).1 < endpoint.1 := by
    simp only [valid, hlast]
  have hstepLast : step (Fin.last n) =
      waveKernel R (endpoint.1 - (points (Fin.last n)).1)
        (endpoint.2 - (points (Fin.last n)).2) := by
    simp only [step, hlast]
  simp only [ho, hprefix, ← hvalidLast, ← hstepLast]
  split_ifs <;> simp_all

end SWEColored
