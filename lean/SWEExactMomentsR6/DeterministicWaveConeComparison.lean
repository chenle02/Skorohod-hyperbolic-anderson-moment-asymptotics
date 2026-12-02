module

public import SWEExactMomentsR6.DeterministicWaveUniformUpper
import Mathlib.Tactic

/-!
Unqualified numbered references are to the deterministic wave note, arXiv:2611.38873v1.
-/

@[expose] public section
set_option autoImplicit false

open MeasureTheory Set SWER6Amplitude

namespace SWEColored

/-- A closed forward-cone relation between two evaluation points puts
the backward cone of the first inside that of the second. The spatial
edges are open and the time coordinate may start at zero. -/
theorem waveBackwardCone_subset {R : ℝ} {s t : UnitTime} {x y : ℝ}
    (hst : s ≤ t) (hxy : |x-y| ≤ R*(t.val-s.val)) :
    {q : ℝ × ℝ | 0 ≤ q.1 ∧ q.1 < s.val ∧ |y-q.2| < R*(s.val-q.1)} ⊆
      {q : ℝ × ℝ | 0 ≤ q.1 ∧ q.1 < t.val ∧ |x-q.2| < R*(t.val-q.1)} := by
  intro q hq
  refine ⟨hq.1,hq.2.1.trans_le hst,?_⟩
  have hsum := abs_add_le (x-y) (y-q.2)
  rw [show x-y+(y-q.2)=x-q.2 by ring] at hsum
  refine (hsum.trans_lt (add_lt_add_of_le_of_lt hxy hq.2.2)).trans_le ?_
  ring_nf
  exact le_rfl

private theorem waveDuhamelKernel_mono_cone {R : ℝ} (hR : 0 < R)
    {s t : UnitTime} {x y : ℝ}
    (hst : s ≤ t) (hxy : |x-y| ≤ R*(t.val-s.val)) (q : ℝ × ℝ) :
    waveDuhamelKernel R s y q ≤ waveDuhamelKernel R t x q := by
  have hnonneg : 0 ≤ waveDuhamelKernel R t x q := by
    unfold waveDuhamelKernel
    split
    · exact waveKernel_nonneg hR _ _
    · exact le_rfl
  by_cases hs : q.1 ∈ Ioo 0 s.val
  · by_cases hx : |y-q.2| < R*(s.val-q.1)
    · have hq := waveBackwardCone_subset hst hxy
        (show q ∈ {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 < s.val ∧ |y-p.2| < R*(s.val-p.1)}
          from ⟨hs.1.le,hs.2,hx⟩)
      have ht : q.1 ∈ Ioo 0 t.val := ⟨hs.1,hq.2.1⟩
      simp only [waveDuhamelKernel,ite_eq_left hs,ite_eq_left ht,waveKernel,
        ite_eq_left hx,ite_eq_left hq.2.2,le_refl]
    · simpa only [waveDuhamelKernel,ite_eq_left hs,waveKernel,ite_eq_right hx] using hnonneg
  · simpa only [waveDuhamelKernel,ite_eq_right hs] using hnonneg

/-- The solution with unit initial displacement and zero initial
velocity is strictly positive, since its constant term is one and
all higher terms are nonnegative. -/
theorem WavePotentialHypA.endpoint_pos {B R : ℝ} {w : ℝ → ℝ} {V : UnitTime → ℝ → ℝ}
    (h : WavePotentialHypA B w V) (hR : 0 < R) (t : UnitTime) (x : ℝ) :
    0 < deterministicWaveEndpoint R V t x :=
  zero_lt_one.trans_le (deterministicWaveEndpoint_one_le hR V t x h.nonneg)

/-- The unit-data solution is jointly continuous for the lower-bound
argument, including the ends of unit time. -/
theorem WavePotentialHypA.endpoint_continuous {B R : ℝ} {w : ℝ → ℝ} {V : UnitTime → ℝ → ℝ}
    (h : WavePotentialHypA B w V) (hR : 0 < R) :
    Continuous (fun q : UnitTime × ℝ => deterministicWaveEndpoint R V q.1 q.2) := by
  have hB : 0 ≤ B := (h.nonneg ⟨0,by simp⟩ 0).trans (h.bounded ⟨0,by simp⟩ 0)
  have hVB (s : UnitTime) (x : ℝ) : |V s x| ≤ B := by
    rw [abs_of_nonneg (h.nonneg s x)]
    exact h.bounded s x
  have he : (fun q : UnitTime × ℝ => deterministicWaveEndpoint R V q.1 q.2) =
      fun q => freeWaveSolution R V (fun _ _ => 1) q.1 q.2 :=
    funext fun q => deterministicWaveEndpoint_eq_freeWaveSolution_one hR hB h.measurable hVB q.1 q.2
  rw [he]
  exact continuous_freeWaveSolution hR hB zero_le_one h.measurable continuous_const hVB
    (by norm_num)

/-- Lemma 4.1, equation (4.1). The comparison holds for
0 ≤ s ≤ t ≤ 1 and every |x-y| ≤ R(t-s), including both edge rays. -/
theorem WavePotentialHypA.endpoint_cone_le {B R : ℝ} {w : ℝ → ℝ} {V : UnitTime → ℝ → ℝ}
    (h : WavePotentialHypA B w V) (hR : 0 < R) {s t : UnitTime} {x y : ℝ}
    (hst : s ≤ t) (hxy : |x-y| ≤ R*(t.val-s.val)) :
    deterministicWaveEndpoint R V s y ≤ deterministicWaveEndpoint R V t x := by
  let U := deterministicWaveEndpoint R V
  have hB : 0 ≤ B := (h.nonneg s y).trans (h.bounded s y)
  have hVB (r : UnitTime) (z : ℝ) : |V r z| ≤ B := by
    rw [abs_of_nonneg (h.nonneg r z)]
    exact h.bounded r z
  have hUm : Measurable (fun p : UnitTime × ℝ => U p.1 p.2) :=
    (h.endpoint_continuous hR).measurable
  let C := Real.cosh (R*Real.sqrt B)
  have hUC (r : UnitTime) (z : ℝ) : |U r z| ≤ C := by
    change |deterministicWaveEndpoint R V r z| ≤ C
    rw [deterministicWaveEndpoint_eq_freeWaveSolution_one hR hB h.measurable hVB r z]
    simpa only [C,one_mul,Real.norm_eq_abs] using freeWaveSolution_norm_le hR hB zero_le_one h.measurable
      (F := fun _ _ => 1) measurable_const hVB (by norm_num) r z
  have hVs (q : ℝ × ℝ) : 0 ≤ extendUnitPotential V q := by
    unfold extendUnitPotential
    split
    · exact h.nonneg _ _
    · exact le_rfl
  have hUs (q : ℝ × ℝ) : 0 ≤ extendUnitPotential U q := by
    unfold extendUnitPotential
    split
    · exact (h.endpoint_pos hR _ _).le
    · exact le_rfl
  have hi := waveDuhamelStep_integrable hR hB (Real.cosh_pos _).le
    h.measurable hUm hVB hUC s y
  have hj := waveDuhamelStep_integrable hR hB (Real.cosh_pos _).le
    h.measurable hUm hVB hUC t x
  have hstep : waveDuhamelStep R V U s y ≤ waveDuhamelStep R V U t x := by
    rw [waveDuhamelStep_eq_integral_kernel, waveDuhamelStep_eq_integral_kernel]
    exact integral_mono hi hj fun q =>
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (waveDuhamelKernel_mono_cone hR hst hxy q) (hVs q))
        (hUs q)
  rw [deterministicWaveEndpoint_fixedPoint hR hB h.measurable hVB s y,
    deterministicWaveEndpoint_fixedPoint hR hB h.measurable hVB t x]
  exact add_le_add (le_refl 1) (mul_le_mul_of_nonneg_left hstep (sq_nonneg R))

/-- The time-monotonicity consequence of Lemma 4.1 at any fixed
spatial position. -/
theorem WavePotentialHypA.endpoint_monotone_time {B R : ℝ} {w : ℝ → ℝ}
    {V : UnitTime → ℝ → ℝ} (h : WavePotentialHypA B w V) (hR : 0 < R) (x : ℝ) :
    Monotone (fun t : UnitTime => deterministicWaveEndpoint R V t x) := by
  intro s t hst
  refine h.endpoint_cone_le hR hst ?_
  rw [sub_self,abs_zero]
  exact mul_nonneg hR.le (sub_nonneg.mpr hst)

end SWEColored
