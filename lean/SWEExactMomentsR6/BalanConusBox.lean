module

public import SWEExactMomentsR6.OrderedWaveMass
import Mathlib.Tactic

@[expose] public section
set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SWEColored

open SWER6Amplitude

/-- The indexed time window in the first half of unit time, translated by
one half for the second chain. The index starts at zero. -/
def balanConusTimeWindow {n : ℕ} (right : Bool) (j : Fin n) : Set ℝ :=
  let shift : ℝ := if right then 1 / 2 else 0
  let step : ℝ := 1 / (8 * (n : ℝ))
  Ioo (shift + (4 * (j.val : ℝ) + 1) * step)
      (shift + (4 * (j.val : ℝ) + 3) * step)

/-- The two chains use disjoint spatial intervals, with zero between them. -/
def balanConusSpaceWindow (n : ℕ) (R : ℝ) (right : Bool) : Set ℝ :=
  let d := R / (32 * (n : ℝ))
  if right then Ioo 0 d else Ioo (-d) 0

/-- The ordered chain rectangle used to bound the specialized second moment. -/
def balanConusChainBox (n : ℕ) (R : ℝ) (right : Bool) : Set (Fin n → ℝ × ℝ) :=
  pi univ (fun j => balanConusTimeWindow right j ×ˢ balanConusSpaceWindow n R right)

theorem measurableSet_balanConusChainBox (n : ℕ) (R : ℝ) (right : Bool) :
    MeasurableSet (balanConusChainBox n R right) := by
  unfold balanConusChainBox
  apply MeasurableSet.pi (Set.to_countable _)
  intro j _
  apply MeasurableSet.prod measurableSet_Ioo
  cases right <;> exact measurableSet_Ioo

/-- The windows leave at least one eighth of a mesh unit at either end of
their half of the unit interval. -/
theorem balanConusTimeWindow_bounds {n : ℕ} {right : Bool} {j : Fin n} {t : ℝ}
    (ht : t ∈ balanConusTimeWindow right j) :
    (if right then (1 : ℝ) / 2 else 0) + 1 / (8 * (n : ℝ)) < t ∧
      t < (if right then (1 : ℝ) / 2 else 0) + 1 / 2 - 1 / (8 * (n : ℝ)) := by
  let step : ℝ := 1 / (8 * (n : ℝ))
  let shift : ℝ := if right then 1 / 2 else 0
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt j.isLt)
  have hstep : 0 < step := by dsimp [step]; positivity
  have hmesh : (4 * (n : ℝ)) * step = 1 / 2 := by
    dsimp [step]
    field_simp
    norm_num
  have hj0 : (0 : ℝ) ≤ j.val := by positivity
  have hjn : (j.val : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  change shift + (4 * (j.val : ℝ) + 1) * step < t ∧
    t < shift + (4 * (j.val : ℝ) + 3) * step at ht
  change shift + step < t ∧ t < shift + 1 / 2 - step
  constructor
  · nlinarith [mul_nonneg hj0 hstep.le, ht.1]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hjn) hstep.le, ht.2]

private theorem balanConusTimeWindow_gap {n : ℕ} {right : Bool}
    {i j : Fin n} (hij : i.val < j.val) {s t : ℝ}
    (hs : s ∈ balanConusTimeWindow right i) (ht : t ∈ balanConusTimeWindow right j) :
    1 / (4 * (n : ℝ)) < t - s := by
  let step : ℝ := 1 / (8 * (n : ℝ))
  let shift : ℝ := if right then 1 / 2 else 0
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt j.isLt)
  have hstep : 0 < step := by dsimp [step]; positivity
  have hmesh : 1 / (4 * (n : ℝ)) = 2 * step := by
    dsimp [step]
    ring
  have hij' : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hij
  change shift + (4 * (i.val : ℝ) + 1) * step < s ∧
    s < shift + (4 * (i.val : ℝ) + 3) * step at hs
  change shift + (4 * (j.val : ℝ) + 1) * step < t ∧
    t < shift + (4 * (j.val : ℝ) + 3) * step at ht
  rw [hmesh]
  nlinarith [mul_nonneg (sub_nonneg.mpr hij') hstep.le, hs.2, ht.1]

private theorem balanConusSpaceWindow_bounds {n : ℕ} {R x : ℝ} {right : Bool}
    (hd : 0 ≤ R / (32 * (n : ℝ))) (hx : x ∈ balanConusSpaceWindow n R right) :
    -R / (32 * (n : ℝ)) < x ∧ x < R / (32 * (n : ℝ)) := by
  cases right <;> simp only [balanConusSpaceWindow, Bool.false_eq_true, ↓reduceIte,
    mem_Ioo] at hx
  · rw [neg_div]
    exact ⟨hx.1, hx.2.trans_le hd⟩
  · rw [neg_div]
    exact ⟨(neg_nonpos.mpr hd).trans_lt hx.1, hx.2⟩

/-- On either ordered box every successive edge, including the edge to
(1,0), lies strictly inside the cone. The value concerns the chronological
chain and so is independent of the covariance matching. -/
theorem orderedWaveKernel_balanConusChainBox {n : ℕ} {R : ℝ} (hR : 0 < R)
    {right : Bool} {points : Fin n → ℝ × ℝ} (hbox : points ∈ balanConusChainBox n R right) :
    orderedWaveKernel R points (1, 0) = (1 / (2 * R)) ^ n := by
  let q := Fin.snoc (α := fun _ => ℝ × ℝ) points (1, 0)
  have hm (i : Fin n) :
      (points i).1 ∈ balanConusTimeWindow right i ∧
      (points i).2 ∈ balanConusSpaceWindow n R right := hbox i (mem_univ i)
  have hnext (i : Fin n) : q i.succ = (1, 0) ∨
      ∃ j : Fin n, i.val < j.val ∧ q i.succ = points j := by
    by_cases hi : i.val + 1 < n
    · let j : Fin n := ⟨i.val + 1, hi⟩
      have he : i.succ = j.castSucc := Fin.ext rfl
      exact Or.inr ⟨j, Nat.lt_succ_self _, by simp only [he, q, Fin.snoc_castSucc]⟩
    · have he : i.succ = Fin.last n := Fin.ext (by simp; omega)
      exact Or.inl (by simp only [he, q, Fin.snoc_last])
  have hgap (i : Fin n) : 1 / (8 * (n : ℝ)) < (q i.succ).1 - (points i).1 := by
    have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
    rcases hnext i with hlast | ⟨j, hij, hpoint⟩
    · have hh := (balanConusTimeWindow_bounds (hm i).1).2
      rw [hlast]
      cases right <;> norm_num only [Bool.false_eq_true, ↓reduceIte, zero_add] at hh <;> linarith
    · have hh := balanConusTimeWindow_gap hij (hm i).1 (hm j).1
      have hle : (1 : ℝ) / (8 * (n : ℝ)) ≤ 1 / (4 * (n : ℝ)) := by
        apply one_div_le_one_div_of_le (by positivity)
        linarith
      rw [hpoint]
      exact hle.trans_lt hh
  have hedge (i : Fin n) :
      |(q i.succ).2 - (points i).2| < R * ((q i.succ).1 - (points i).1) := by
    have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
    have hd : 0 < R / (32 * (n : ℝ)) := by positivity
    have hp := balanConusSpaceWindow_bounds hd.le (hm i).2
    have hq : -R / (32 * (n : ℝ)) < (q i.succ).2 ∧ (q i.succ).2 < R / (32 * (n : ℝ)) := by
      rcases hnext i with hlast | ⟨j, _, hpoint⟩
      · rw [hlast, neg_div]
        exact ⟨neg_lt_zero.mpr hd, hd⟩
      · rw [hpoint]
        exact balanConusSpaceWindow_bounds hd.le (hm j).2
    have habs : |(q i.succ).2 - (points i).2| < 2 * (R / (32 * (n : ℝ))) := by
      rw [abs_lt]
      rw [neg_div] at hp hq
      constructor <;> linarith [hp.1, hp.2, hq.1, hq.2]
    calc
      _ < 2 * (R / (32 * (n : ℝ))) := habs
      _ = R * (1 / (16 * (n : ℝ))) := by ring
      _ ≤ R * (1 / (8 * (n : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ hR.le
        apply one_div_le_one_div_of_le (by positivity)
        linarith
      _ < _ := mul_lt_mul_of_pos_left (hgap i) hR
  have hord (i : Fin n) : 0 < (points i).1 ∧ (points i).1 < (q i.succ).1 := by
    have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
    have hstep : (0 : ℝ) < 1 / (8 * (n : ℝ)) := by positivity
    have ht := (balanConusTimeWindow_bounds (hm i).1).1
    refine ⟨?_, by linarith [hgap i]⟩
    have hshift : 0 ≤ (if right then (1 : ℝ) / 2 else 0) := by cases right <;> norm_num
    linarith only [hshift, hstep, ht]
  have hweight (i : Fin n) : waveKernel R ((q i.succ).1 - (points i).1)
      ((q i.succ).2 - (points i).2) = 1 / (2 * R) := ite_eq_left (hedge i)
  classical
  change (if ∀ i : Fin n, 0 < (points i).1 ∧ (points i).1 < (q i.succ).1 then
    ∏ i : Fin n, waveKernel R ((q i.succ).1 - (points i).1) ((q i.succ).2 - (points i).2)
    else 0) = _
  simp only [ite_eq_left hord, hweight, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The product of the time length (1/(4n)) and the spatial length (R/(32n))
occurs once per coordinate of either chain. -/
theorem orderedChainMeasure_balanConusChainBox {n : ℕ} (hn : 0 < n) {R : ℝ}
    (hR : 0 < R) (right : Bool) :
    orderedChainMeasure (Ici 0) n (balanConusChainBox n R right) =
      ENNReal.ofReal ((R / (128 * (n : ℝ) ^ 2)) ^ n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hstep : (0 : ℝ) < 1 / (8 * (n : ℝ)) := by positivity
  have htime (j : Fin n) :
      (volume.restrict (Ici (0 : ℝ))) (balanConusTimeWindow right j) =
        ENNReal.ofReal (1 / (4 * (n : ℝ))) := by
    have hsub : balanConusTimeWindow right j ⊆ Ici 0 := by
      intro t ht
      have hb := (balanConusTimeWindow_bounds ht).1
      change 0 ≤ t
      have hshift : 0 ≤ (if right then (1 : ℝ) / 2 else 0) := by cases right <;> norm_num
      linarith only [hshift, hstep, hb]
    have hm : MeasurableSet (balanConusTimeWindow right j) := measurableSet_Ioo
    rw [Measure.restrict_apply hm, inter_eq_left.mpr hsub]
    simp only [balanConusTimeWindow, Real.volume_Ioo]
    congr 1
    ring
  have hspace : volume (balanConusSpaceWindow n R right) =
      ENNReal.ofReal (R / (32 * (n : ℝ))) := by
    cases right <;> simp [balanConusSpaceWindow, Real.volume_Ioo]
  rw [orderedChainMeasure, balanConusChainBox, Measure.pi_pi]
  simp_rw [Measure.prod_prod, htime, hspace]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_mul (by positivity)]
  have hlen : 1 / (4 * (n : ℝ)) * (R / (32 * (n : ℝ))) = R / (128 * (n : ℝ) ^ 2) := by ring
  rw [hlen, ENNReal.ofReal_pow (by positivity)]

/-- The pair box has measure ( (R/(128n²))^{2n} ) under the same product
measure used for both ordered chains in the moment series. -/
theorem orderedChainMeasure_pair_balanConusChainBox {n : ℕ} (hn : 0 < n) {R : ℝ}
    (hR : 0 < R) :
    ((orderedChainMeasure (Ici 0) n).prod (orderedChainMeasure (Ici 0) n))
      (balanConusChainBox n R false ×ˢ balanConusChainBox n R true) =
      ENNReal.ofReal ((R / (128 * (n : ℝ) ^ 2)) ^ (2 * n)) := by
  let : SigmaFinite (orderedChainMeasure (Ici 0) n) := by unfold orderedChainMeasure; infer_instance
  rw [Measure.prod_prod, orderedChainMeasure_balanConusChainBox hn hR,
    orderedChainMeasure_balanConusChainBox hn hR, ← ENNReal.ofReal_mul (by positivity)]
  rw [← pow_add, two_mul]

end SWEColored
