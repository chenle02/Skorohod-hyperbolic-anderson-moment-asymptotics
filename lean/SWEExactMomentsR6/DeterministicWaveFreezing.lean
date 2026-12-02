module

public import SWEExactMomentsR6.DeterministicWavePropagation
public import SWEExactMomentsR6.ColoredVariational
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic

/-!
Unqualified numbered references are to the deterministic wave note, arXiv:2611.38873v1.
-/

@[expose] public section
set_option autoImplicit false

open MeasureTheory Set Filter SWER6Amplitude
open scoped Topology ContDiff

namespace SWEColored

/-- Left endpoint of the block indexed by i in the equal partition. -/
noncomputable def waveBlockStart (m : ℕ) (i : Fin m) : UnitTime :=
  ⟨(i.val : ℝ) / (m : ℝ), by
    have hm : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by have := i.isLt; omega)
    have hi : (i.val : ℝ) ≤ (m : ℝ) := by exact_mod_cast i.isLt.le
    exact ⟨div_nonneg (Nat.cast_nonneg _) hm.le, (div_le_one₀ hm).mpr hi⟩⟩

/-- The half-open equal partition, with time one assigned to the final block. -/
noncomputable def waveBlockIndex (m : ℕ) (hm : 0 < m) (t : UnitTime) : Fin m :=
  ⟨min (Nat.floor ((m : ℝ)*t.val)) (m-1), (min_le_right _ _).trans_lt (by omega)⟩

theorem waveBlockIndex_mem_closed {m : ℕ} (hm : 0 < m) (t : UnitTime) :
    t.val ∈ Icc ((waveBlockStart m (waveBlockIndex m hm t)).val)
      (((waveBlockIndex m hm t).val+1 : ℕ) / (m : ℝ)) := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have ht := t.property
  let j := Nat.floor ((m : ℝ)*t.val)
  have hn : 0 ≤ (m : ℝ)*t.val := mul_nonneg hmR.le ht.1
  have hjlo : (j : ℝ) ≤ (m : ℝ)*t.val := Nat.floor_le hn
  have hjhi : (m : ℝ)*t.val < (j : ℝ)+1 := Nat.lt_floor_add_one _
  change (↑(min j (m-1)) / (m : ℝ) ≤ t.val) ∧
    t.val ≤ ↑(min j (m-1)+1) / (m : ℝ)
  constructor
  · apply (div_le_iff₀ hmR).mpr
    rw [mul_comm t.val]
    exact (Nat.cast_le.mpr (min_le_left j (m-1))).trans hjlo
  · apply (le_div_iff₀ hmR).mpr
    rw [mul_comm t.val]
    by_cases hj : j ≤ m-1
    · rw [min_eq_left hj, Nat.cast_add, Nat.cast_one]
      exact hjhi.le
    · rw [min_eq_right (le_of_not_ge hj), show m-1+1 = m by omega]
      exact (mul_le_mul_of_nonneg_left ht.2 hmR.le).trans_eq (mul_one _)

theorem waveBlockIndex_eq_of_mem_block {m : ℕ} (hm : 0 < m) (i : Fin m) (t : UnitTime)
    (ht : t.val ∈ Ico (waveBlockStart m i).val ((i.val+1 : ℕ) / (m : ℝ))) :
    waveBlockIndex m hm t = i := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have h₁ := (div_le_iff₀ hmR).1 ht.1
  have h₂ := (lt_div_iff₀ hmR).1 ht.2
  have hfloor : Nat.floor ((m : ℝ)*t.val) = i.val := by
    refine (Nat.floor_eq_iff (mul_nonneg hmR.le t.property.1)).2 ⟨?_, ?_⟩
    · simpa only [waveBlockStart, mul_comm t.val] using h₁
    · simpa only [Nat.cast_add, Nat.cast_one, mul_comm t.val] using h₂
  apply Fin.ext
  change min (Nat.floor ((m : ℝ)*t.val)) (m-1) = i.val
  rw [hfloor, min_eq_left (by omega)]

theorem waveBlockIndex_one {m : ℕ} (hm : 0 < m) :
    (waveBlockIndex m hm (⟨1,by simp⟩ : UnitTime)).val = m-1 := by
  change min (Nat.floor ((m : ℝ)*1)) (m-1) = m-1
  simp only [mul_one, Nat.floor_natCast]
  exact min_eq_right (by omega)

private theorem measurable_waveBlockIndex (m : ℕ) (hm : 0 < m) :
    Measurable (waveBlockIndex m hm) := by
  have hf : Measurable (fun t : UnitTime => Nat.floor ((m : ℝ)*t.val)) :=
    (measurable_const.mul continuous_subtype_val.measurable).nat_floor
  have hfin : Measurable (fun k : ℕ => (⟨min k (m-1),
      (min_le_right _ _).trans_lt (by omega)⟩ : Fin m)) := measurable_of_countable _
  exact hfin.comp hf

/-- The envelope on a single block, frozen at the left endpoint. -/
noncomputable def frozenWaveBlock (m : ℕ) (w : ℝ → ℝ) (V : UnitTime → ℝ → ℝ) (i : Fin m)
    (x : ℝ) : ℝ := V (waveBlockStart m i) x + w (1/(m : ℝ))

/-- The note's piecewise-constant upper potential, with the last value
assigned also at time one. -/
noncomputable def frozenWavePotential (m : ℕ) (hm : 0 < m) (w : ℝ → ℝ)
    (V : UnitTime → ℝ → ℝ) (t : UnitTime) (x : ℝ) : ℝ :=
  frozenWaveBlock m w V (waveBlockIndex m hm t) x

theorem frozenWavePotential_eq_on_block {m : ℕ} (hm : 0 < m) (w : ℝ → ℝ)
    (V : UnitTime → ℝ → ℝ) (i : Fin m) (t : UnitTime) (x : ℝ)
    (ht : t.val ∈ Ico (waveBlockStart m i).val ((i.val+1 : ℕ) / (m : ℝ))) :
    frozenWavePotential m hm w V t x = frozenWaveBlock m w V i x := by
  rw [frozenWavePotential, waveBlockIndex_eq_of_mem_block hm i t ht]

theorem measurable_frozenWavePotential {m : ℕ} (hm : 0 < m) (w : ℝ → ℝ)
    {V : UnitTime → ℝ → ℝ} (hV : Measurable (fun q : UnitTime × ℝ => V q.1 q.2)) :
    Measurable (fun q : UnitTime × ℝ => frozenWavePotential m hm w V q.1 q.2) := by
  have hstart : Measurable (waveBlockStart m) := measurable_of_countable _
  have hg : Measurable (fun q : UnitTime × ℝ => (waveBlockStart m (waveBlockIndex m hm q.1),q.2)) :=
    ((hstart.comp (measurable_waveBlockIndex m hm)).comp measurable_fst).prodMk measurable_snd
  exact (hV.comp hg).add_const _

private theorem waveMesh_mem_unit {m : ℕ} (hm : 0 < m) : 1/(m : ℝ) ∈ Icc (0 : ℝ) 1 := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hm₁ : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  exact ⟨(one_div_pos.mpr hmR).le, (div_le_one₀ hmR).mpr hm₁⟩

/-- On a closed block the frozen value dominates V and is within 2 w(h)
of V. The closed interval also covers the energy on the right endpoint. -/
theorem frozenWaveBlock_compare {m : ℕ} (hm : 0 < m) {w : ℝ → ℝ}
    (hmono : MonotoneOn w (Icc 0 1))
    {V : UnitTime → ℝ → ℝ}
    (hdiff : ∀ t s x, |V t x - V s x| ≤ w |t.val-s.val|)
    (i : Fin m) (t : UnitTime) (x : ℝ)
    (ht : t.val ∈ Icc (waveBlockStart m i).val ((i.val+1 : ℕ) / (m : ℝ))) :
    V t x ≤ frozenWaveBlock m w V i x ∧
      |frozenWaveBlock m w V i x - V t x| ≤ 2*w (1/(m : ℝ)) := by
  have hs : 0 ≤ t.val-(waveBlockStart m i).val := sub_nonneg.mpr ht.1
  have hwidth : t.val-(waveBlockStart m i).val ≤ 1/(m : ℝ) := by
    change t.val - (i.val : ℝ)/(m : ℝ) ≤ _
    have h := sub_le_sub_right ht.2 ((i.val : ℝ)/(m : ℝ))
    rwa [Nat.cast_add, Nat.cast_one, add_div, add_sub_cancel_left] at h
  have hmesh := waveMesh_mem_unit hm
  have hmod := (hdiff t (waveBlockStart m i) x).trans
    (hmono (show |t.val-(waveBlockStart m i).val| ∈ Icc (0 : ℝ) 1 from
      ⟨abs_nonneg _, (by rw [abs_of_nonneg hs]; exact hwidth.trans hmesh.2)⟩) hmesh
      (by rw [abs_of_nonneg hs]; exact hwidth))
  obtain ⟨hlo, hhi⟩ := abs_le.mp hmod
  constructor
  · unfold frozenWaveBlock
    linarith
  · unfold frozenWaveBlock
    have h0 : 0 ≤ V (waveBlockStart m i) x + w (1/(m : ℝ)) - V t x := by linarith
    rw [abs_of_nonneg h0]
    linarith

theorem frozenWavePotential_dominates {m : ℕ} (hm : 0 < m) {w : ℝ → ℝ}
    (hmono : MonotoneOn w (Icc 0 1)) {V : UnitTime → ℝ → ℝ}
    (hdiff : ∀ t s x, |V t x - V s x| ≤ w |t.val-s.val|) (t : UnitTime) (x : ℝ) :
    V t x ≤ frozenWavePotential m hm w V t x :=
  (frozenWaveBlock_compare hm hmono hdiff (waveBlockIndex m hm t) t x
    (waveBlockIndex_mem_closed hm t)).1

theorem frozenWavePotential_nonneg_bounded {m : ℕ} (hm : 0 < m) {w : ℝ → ℝ}
    {V : UnitTime → ℝ → ℝ} {B : ℝ} (hw : 0 ≤ w (1/(m : ℝ)))
    (hV0 : ∀ t x, 0 ≤ V t x) (hVB : ∀ t x, V t x ≤ B) (t : UnitTime) (x : ℝ) :
    0 ≤ frozenWavePotential m hm w V t x ∧ frozenWavePotential m hm w V t x ≤ B + w (1/(m : ℝ)) := by
  unfold frozenWavePotential frozenWaveBlock
  exact ⟨add_nonneg (hV0 _ _) hw, add_le_add (hVB _ _) le_rfl⟩

/-- Pointwise comparison of nonnegative potentials carries over to the
actual deterministic endpoint by comparing the Picard coefficients. -/
theorem deterministicWaveEndpoint_mono_potential {R : ℝ} (hR : 0 < R)
    {V W : UnitTime → ℝ → ℝ} {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hV : Measurable (fun q : UnitTime × ℝ => V q.1 q.2))
    (hW : Measurable (fun q : UnitTime × ℝ => W q.1 q.2))
    (hV0 : ∀ t x, 0 ≤ V t x) (hVW : ∀ t x, V t x ≤ W t x)
    (hVB : ∀ t x, V t x ≤ B) (hWC : ∀ t x, W t x ≤ C)
    (t : UnitTime) (x : ℝ) :
    deterministicWaveEndpoint R V t x ≤ deterministicWaveEndpoint R W t x := by
  have hW0 (s : UnitTime) (y : ℝ) := (hV0 s y).trans (hVW s y)
  have hB' (s : UnitTime) (y : ℝ) : |V s y| ≤ B := by simpa only [abs_of_nonneg (hV0 s y)] using hVB s y
  have hC' (s : UnitTime) (y : ℝ) : |W s y| ≤ C := by simpa only [abs_of_nonneg (hW0 s y)] using hWC s y
  have hcmp (q : ℝ × ℝ) : 0 ≤ extendUnitPotential V q ∧ extendUnitPotential V q ≤ extendUnitPotential W q := by
    by_cases hq : q.1 ∈ Icc (0 : ℝ) 1
    · simpa only [extendUnitPotential, dite_eq_left hq] using ⟨hV0 ⟨q.1,hq⟩ q.2,hVW ⟨q.1,hq⟩ q.2⟩
    · simp only [extendUnitPotential, dite_eq_right hq, le_refl, and_self]
  have hcoef (n : ℕ) : deterministicWaveCoefficient R V n t x ≤ deterministicWaveCoefficient R W n t x := by
    unfold deterministicWaveCoefficient
    apply integral_mono
      (deterministicWaveCoefficient_bound hR V B hB hV hB' n t x).1
      (deterministicWaveCoefficient_bound hR W C hC hW hC' n t x).1
    intro p
    exact mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod₀ (fun j _ => (hcmp (p j)).1) (fun j _ => (hcmp (p j)).2))
      (orderedWaveKernel_nonneg hR _ _)
  let f (n : ℕ) := R^(2*(n+1)) * deterministicWaveCoefficient R V (n+1) t x
  let g (n : ℕ) := R^(2*(n+1)) * deterministicWaveCoefficient R W (n+1) t x
  have hf : Summable f := (deterministicWaveSeries_summable hR V B hB hV hB' t x).of_norm
  have hg : Summable g := (deterministicWaveSeries_summable hR W C hC hW hC' t x).of_norm
  change 1 + (∑' n, f n) ≤ 1 + ∑' n, g n
  exact add_le_add le_rfl (hf.tsum_le_tsum
    (fun n => mul_le_mul_of_nonneg_left (hcoef (n+1)) (pow_nonneg hR.le _)) hg)

def waveCutoffBump : ContDiffBump (0 : ℝ) :=
  ⟨1,2,one_pos,by norm_num⟩

/-- The note's scaled compact initial profile χ(x/(R+1)). -/
noncomputable def waveCutoffProfile (R x : ℝ) : ℝ :=
  waveCutoffBump (x/(R+1))

theorem waveCutoffProfile_smooth (R : ℝ) : ContDiff ℝ ∞ (waveCutoffProfile R) :=
  waveCutoffBump.contDiff.comp (contDiff_id.div_const _)

theorem waveCutoffProfile_bounds (R x : ℝ) :
    0 ≤ waveCutoffProfile R x ∧ waveCutoffProfile R x ≤ 1 :=
  ⟨waveCutoffBump.nonneg, waveCutoffBump.le_one⟩

theorem waveCutoffProfile_one_on_cone {R : ℝ} (hR : 0 < R) :
    EqOn (waveCutoffProfile R) (fun _ => 1) (Icc (-R) R) := by
  intro x hx
  unfold waveCutoffProfile
  apply waveCutoffBump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_div,
    abs_of_nonneg (by positivity : 0 ≤ R+1)]
  change |x| / (R+1) ≤ 1
  apply (div_le_one₀ (by positivity : 0 < R+1)).mpr
  exact (abs_le.mpr hx).trans (by linarith)

theorem waveCutoffProfile_zero_outside {R : ℝ} (hR : 0 < R) (x : ℝ)
    (hx : 2*(R+1) < |x|) : waveCutoffProfile R x = 0 := by
  unfold waveCutoffProfile
  apply waveCutoffBump.zero_of_le_dist
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_nonneg (by positivity : 0 ≤ R+1)]
  change (2 : ℝ) ≤ |x|/(R+1)
  exact (le_div_iff₀ (by positivity : 0 < R+1)).mpr hx.le

/-- Freezing preserves smoothness of the spatial section on each slab. -/
theorem frozenWaveBlock_smoothSpace {m : ℕ} (w : ℝ → ℝ)
    {V : UnitTime → ℝ → ℝ} (hV : ∀ t, ContDiff ℝ ∞ (V t)) (i : Fin m) :
    ContDiff ℝ ∞ (frozenWaveBlock m w V i) :=
  (hV (waveBlockStart m i)).add contDiff_const

/-- Consecutive upper frozen potentials differ by at most one modulus
increment. The common upward shift cancels. -/
theorem frozenWaveBlock_adjacent_abs_sub_le {m : ℕ} (w : ℝ → ℝ)
    {V : UnitTime → ℝ → ℝ} (hdiff : ∀ t s x, |V t x - V s x| ≤ w |t.val-s.val|)
    {i j : Fin m} (hj : j.val = i.val+1) (x : ℝ) :
    |frozenWaveBlock m w V j x - frozenWaveBlock m w V i x| ≤ w (1/(m : ℝ)) := by
  have hmR : 0 < (m : ℝ) := by
    exact_mod_cast (show 0 < m by have := i.isLt; omega)
  have ht : (waveBlockStart m j).val - (waveBlockStart m i).val = 1/(m : ℝ) := by
    change (j.val : ℝ)/(m : ℝ) - (i.val : ℝ)/(m : ℝ) = _
    rw [hj, Nat.cast_add, Nat.cast_one, add_div, add_sub_cancel_left]
  unfold frozenWaveBlock
  rw [add_sub_add_right_eq_sub]
  have h := hdiff (waveBlockStart m j) (waveBlockStart m i) x
  rwa [ht, abs_of_nonneg (one_div_nonneg.mpr hmR.le)] at h

/-- The actual localized Picard solution of (3.2). -/
noncomputable def frozenWaveSolution (m : ℕ) (hm : 0 < m) (w : ℝ → ℝ)
    (V : UnitTime → ℝ → ℝ) (R : ℝ) (t : UnitTime) (x : ℝ) : ℝ :=
  freeWaveSolution R (frozenWavePotential m hm w V)
    (wavePositionFreeTerm R (waveCutoffProfile R)) t x

/-- Boundedness, measurability and the fixed-point equation for (3.2)
with the scaled initial displacement. -/
theorem frozenWaveSolution_spec {m : ℕ} (hm : 0 < m) {R B : ℝ} (hR : 0 < R) (hB : 0 ≤ B)
    {w : ℝ → ℝ} (hw : 0 ≤ w (1/(m : ℝ)))
    {V : UnitTime → ℝ → ℝ} (hV : Measurable (fun q : UnitTime × ℝ => V q.1 q.2))
    (hV0 : ∀ t x, 0 ≤ V t x) (hVB : ∀ t x, V t x ≤ B) :
    Measurable (fun q : UnitTime × ℝ => frozenWaveSolution m hm w V R q.1 q.2) ∧
      (∀ t x, |frozenWaveSolution m hm w V R t x| ≤
        Real.cosh (R*Real.sqrt (B+w (1/(m : ℝ))))) ∧
      ∀ t x, frozenWaveSolution m hm w V R t x =
        wavePositionFreeTerm R (waveCutoffProfile R) t x +
          R^2 * waveDuhamelStep R (frozenWavePotential m hm w V)
            (frozenWaveSolution m hm w V R) t x := by
  let W := frozenWavePotential m hm w V
  have hW : Measurable (fun q : UnitTime × ℝ => W q.1 q.2) :=
    measurable_frozenWavePotential hm w hV
  have hWB (t : UnitTime) (x : ℝ) : |W t x| ≤ B+w (1/(m : ℝ)) := by
    have hh := frozenWavePotential_nonneg_bounded hm hw hV0 hVB t x
    exact (abs_of_nonneg hh.1).trans_le hh.2
  have hχ : Measurable (waveCutoffProfile R) := (waveCutoffProfile_smooth R).continuous.measurable
  have hχB (x : ℝ) : |waveCutoffProfile R x| ≤ 1 := by
    have h := waveCutoffProfile_bounds R x
    exact (abs_of_nonneg h.1).trans_le h.2
  obtain ⟨hF,hFB⟩ := wavePositionFreeTerm_measurable_bounded R hχ hχB
  refine ⟨measurable_freeWaveSolution R hW hF, ?_, ?_⟩
  · intro t x
    have h := freeWaveSolution_norm_le hR (add_nonneg hB hw) zero_le_one hW hF hWB hFB t x
    simpa only [frozenWaveSolution, Real.norm_eq_abs, one_mul, W] using h
  · exact wavePositionSolution_fixedPoint hR (add_nonneg hB hw) zero_le_one hW hχ hWB hχB

/-- Lemma 3.2's printed finite-propagation interval for the solution of (3.2). -/
theorem frozenWaveSolution_tsupport_subset {m : ℕ} (hm : 0 < m) {R : ℝ} (hR : 0 < R)
    (w : ℝ → ℝ) (V : UnitTime → ℝ → ℝ) (t : UnitTime) :
    tsupport (frozenWaveSolution m hm w V R t) ⊆
      Icc (-2*(R+1)-R*t.val) (2*(R+1)+R*t.val) := by
  unfold frozenWaveSolution
  simpa only [neg_add_rev, sub_eq_add_neg, add_comm, neg_mul] using
    freeWaveSolution_tsupport_subset_expanded_interval hR (frozenWavePotential m hm w V)
      (waveCutoffProfile_zero_outside hR) t

/-- Lemma 3.3. A bounded measurable solution of (3.2) agrees at (1,0)
with the all-ones-data endpoint for the frozen potential. The original
endpoint is bounded below by one and above by this solution value. -/
theorem frozenWaveFixedPoint_endpoint_compare {m : ℕ} (hm : 0 < m)
    {R B C : ℝ} (hR : 0 < R) (hB : 0 ≤ B) (hC : 0 ≤ C)
    {w : ℝ → ℝ} (hmono : MonotoneOn w (Icc 0 1)) (hw : 0 ≤ w (1/(m : ℝ)))
    {V u : UnitTime → ℝ → ℝ}
    (hV : Measurable (fun q : UnitTime × ℝ => V q.1 q.2))
    (hV0 : ∀ t x, 0 ≤ V t x) (hVB : ∀ t x, V t x ≤ B)
    (hdiff : ∀ t s x, |V t x - V s x| ≤ w |t.val-s.val|)
    (hu : Measurable (fun q : UnitTime × ℝ => u q.1 q.2))
    (huC : ∀ t x, |u t x| ≤ C)
    (hueq : ∀ t x, u t x = wavePositionFreeTerm R (waveCutoffProfile R) t x +
      R^2 * waveDuhamelStep R (frozenWavePotential m hm w V) u t x) :
    u (⟨1,by simp⟩ : UnitTime) 0 =
      deterministicWaveEndpoint R (frozenWavePotential m hm w V) (⟨1,by simp⟩ : UnitTime) 0 ∧
    1 ≤ deterministicWaveEndpoint R V (⟨1,by simp⟩ : UnitTime) 0 ∧
    deterministicWaveEndpoint R V (⟨1,by simp⟩ : UnitTime) 0 ≤ u (⟨1,by simp⟩ : UnitTime) 0 := by
  let W := frozenWavePotential m hm w V
  let t : UnitTime := ⟨1,by simp⟩
  have hW : Measurable (fun q : UnitTime × ℝ => W q.1 q.2) :=
    measurable_frozenWavePotential hm w hV
  have hWB (s : UnitTime) (x : ℝ) : |W s x| ≤ B+w (1/(m : ℝ)) := by
    have h := frozenWavePotential_nonneg_bounded hm hw hV0 hVB s x
    exact (abs_of_nonneg h.1).trans_le h.2
  obtain ⟨hsol,hsB,hsolEq⟩ := frozenWaveSolution_spec hm hR hB hw hV hV0 hVB
  have huni := waveDuhamelFixedPoint_unique hR (add_nonneg hB hw) hC (Real.cosh_pos _).le
    hW hu hsol hWB huC hsB hueq hsolEq
  have he : u t 0 = deterministicWaveEndpoint R W t 0 := by
    rw [huni]
    exact localizedDisplacement_eq_unitEndpoint hR (add_nonneg hB hw) hW hWB
      (waveCutoffProfile_one_on_cone hR)
  refine ⟨he, deterministicWaveEndpoint_one_le hR V t 0 hV0, ?_⟩
  change deterministicWaveEndpoint R V t 0 ≤ u t 0
  rw [he]
  exact deterministicWaveEndpoint_mono_potential hR hB (add_nonneg hB hw) hV hW hV0
    (frozenWavePotential_dominates hm hmono hdiff) hVB
    (fun s x => (hWB s x).trans' (le_abs_self _)) t 0

end SWEColored
