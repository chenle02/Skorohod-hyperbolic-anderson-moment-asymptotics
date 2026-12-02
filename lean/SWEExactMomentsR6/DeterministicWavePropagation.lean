module

public import SWEExactMomentsR6.DeterministicWaveSolution
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic

/-!
Unqualified numbered references are to the deterministic wave note, arXiv:2611.38873v1.
-/

@[expose] public section
set_option autoImplicit false

open MeasureTheory Set Filter SWER6Amplitude
open scoped Topology

namespace SWEColored

private theorem footpoints_mem_initialInterval {R t s x y : ℝ} (hR : 0 < R)
    (hs : 0 ≤ s) (hcone : |x-y| ≤ R*(t-s)) :
    y+R*s ∈ Icc (x-R*t) (x+R*t) ∧ y-R*s ∈ Icc (x-R*t) (x+R*t) := by
  obtain ⟨hl, hr⟩ := abs_le.mp hcone
  have hRs : 0 ≤ R*s := mul_nonneg hR.le hs
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private theorem wavePositionFreeTerm_congr_at_cone {R : ℝ} (hR : 0 < R)
    {χ ψ : ℝ → ℝ} {t s : UnitTime} {x y : ℝ}
    (hχ : EqOn χ ψ (Icc (x-R*t.val) (x+R*t.val)))
    (hcone : |x-y| ≤ R*(t.val-s.val)) :
    wavePositionFreeTerm R χ s y = wavePositionFreeTerm R ψ s y := by
  obtain ⟨hp, hm⟩ := footpoints_mem_initialInterval hR s.property.1 hcone
  unfold wavePositionFreeTerm
  rw [hχ hp, hχ hm]

/-- Agreement of two displacement profiles on the base of the observation's
backward cone gives the same endpoint of the real Picard series. -/
theorem freeWaveSolution_congr_displacement_on_cone {R : ℝ} (hR : 0 < R)
    (V : UnitTime → ℝ → ℝ) {χ ψ : ℝ → ℝ} (t : UnitTime) (x : ℝ)
    (hχ : EqOn χ ψ (Icc (x-R*t.val) (x+R*t.val))) :
    freeWaveSolution R V (wavePositionFreeTerm R χ) t x =
      freeWaveSolution R V (wavePositionFreeTerm R ψ) t x := by
  unfold freeWaveSolution
  apply tsum_congr
  intro n
  congr 1
  unfold freeWaveCoefficient
  apply integral_congr_ae
  filter_upwards with points
  by_cases hz : orderedWaveKernel R points (t.val,x) = 0
  · simp only [hz, zero_mul]
  · congr 1
    cases n with
    | zero =>
      simp only [freeTermAlongChain, extendUnitPotential, dite_eq_left t.property]
      exact wavePositionFreeTerm_congr_at_cone hR hχ (by simp)
    | succ n =>
      obtain ⟨hp, hlt, hcone⟩ := orderedWaveKernel_backwardCone hR hz (0 : Fin (n+1))
      have hs : (points 0).1 ∈ Icc (0 : ℝ) 1 := ⟨hp.le, hlt.le.trans t.property.2⟩
      simp only [freeTermAlongChain, extendUnitPotential, dite_eq_left hs]
      exact wavePositionFreeTerm_congr_at_cone hR hχ hcone.le

private theorem freeWaveSolution_zero_free (R : ℝ) (V : UnitTime → ℝ → ℝ)
    (t : UnitTime) (x : ℝ) :
    freeWaveSolution R V (fun _ _ => 0) t x = 0 := by
  have hf : extendUnitPotential (fun _ _ => 0) = fun _ => 0 := by
    funext q
    simp [extendUnitPotential]
  have hzero {n : ℕ} (points : Fin n → ℝ × ℝ) :
      freeTermAlongChain (fun _ => 0) points (t.val,x) = 0 := by
    cases n <;> rfl
  simp only [freeWaveSolution, freeWaveCoefficient, hf, hzero, mul_zero, integral_zero, tsum_zero]

/-- The support expands at speed R from the initial displacement interval.
This is the finite-propagation statement in Lemma 3.2. -/
theorem freeWaveSolution_eq_zero_outside_expanded_interval {R L : ℝ}
    (hR : 0 < R) (V : UnitTime → ℝ → ℝ) {χ : ℝ → ℝ}
    (hχ : ∀ y : ℝ, L < |y| → χ y = 0) (t : UnitTime) (x : ℝ)
    (hx : L+R*t.val < |x|) :
    freeWaveSolution R V (wavePositionFreeTerm R χ) t x = 0 := by
  have hzero : EqOn χ (fun _ => 0) (Icc (x-R*t.val) (x+R*t.val)) := by
    intro y hy
    apply hχ
    have hdist : |x-y| ≤ R*t.val := by
      rw [abs_le]
      exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have habs : |x| ≤ |x-y| + |y| := by
      simpa only [sub_add_cancel] using abs_add_le (x-y) y
    linarith
  rw [freeWaveSolution_congr_displacement_on_cone hR V t x hzero]
  have hf : wavePositionFreeTerm R (fun _ => 0) = fun _ _ => 0 := by
    funext s y
    simp [wavePositionFreeTerm]
  rw [hf, freeWaveSolution_zero_free]

/-- The closed spatial support is contained in the expanded interval. -/
theorem freeWaveSolution_tsupport_subset_expanded_interval {R L : ℝ}
    (hR : 0 < R) (V : UnitTime → ℝ → ℝ) {χ : ℝ → ℝ}
    (hχ : ∀ y : ℝ, L < |y| → χ y = 0) (t : UnitTime) :
    tsupport (freeWaveSolution R V (wavePositionFreeTerm R χ) t) ⊆
      Icc (-(L+R*t.val)) (L+R*t.val) := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  apply abs_le.mp
  by_contra! h
  exact hx (freeWaveSolution_eq_zero_outside_expanded_interval hR V hχ t x h)

/-- All spatial derivatives vanish outside the expanded support interval
wherever they are taken. Regularity on the support is a separate issue. -/
theorem iteratedDeriv_freeWaveSolution_eq_zero_outside_expanded_interval {R L : ℝ}
    (hR : 0 < R) (V : UnitTime → ℝ → ℝ) {χ : ℝ → ℝ}
    (hχ : ∀ y : ℝ, L < |y| → χ y = 0) (t : UnitTime) (x : ℝ)
    (hx : L+R*t.val < |x|) (j : ℕ) :
    iteratedDeriv j (freeWaveSolution R V (wavePositionFreeTerm R χ) t) x = 0 := by
  have hnear : ∀ᶠ y : ℝ in 𝓝 x, L+R*t.val < |y| :=
    (isOpen_lt continuous_const continuous_abs).mem_nhds hx
  have he : freeWaveSolution R V (wavePositionFreeTerm R χ) t =ᶠ[𝓝 x] (fun _ => 0) :=
    hnear.mono fun y hy =>
      freeWaveSolution_eq_zero_outside_expanded_interval hR V hχ t y hy
  rw [he.iteratedDeriv_eq j]
  exact iteratedDeriv_const_zero

/-- The time derivative within the unit interval vanishes outside
the expanded spatial support interval. -/
theorem derivWithin_freeWaveSolution_time_eq_zero_outside_expanded_interval {R L : ℝ}
    (hR : 0 < R) (V : UnitTime → ℝ → ℝ) {χ : ℝ → ℝ}
    (hχ : ∀ y : ℝ, L < |y| → χ y = 0) (t : UnitTime) (x : ℝ)
    (hx : L+R*t.val < |x|) :
    derivWithin (fun s : ℝ =>
      extendUnitPotential (freeWaveSolution R V (wavePositionFreeTerm R χ)) (s,x))
      (Icc 0 1) t.val = 0 := by
  have ho : IsOpen {s : ℝ | L+R*s < |x|} :=
    isOpen_lt (continuous_const.add (continuous_const.mul continuous_id)) continuous_const
  have hnear : ∀ᶠ s : ℝ in 𝓝 t.val, L+R*s < |x| := ho.mem_nhds hx
  have he :
      (fun s : ℝ => extendUnitPotential (freeWaveSolution R V (wavePositionFreeTerm R χ)) (s,x))
      =ᶠ[𝓝 t.val] fun _ => 0 := by
    filter_upwards [hnear] with s hs
    by_cases ht : s ∈ Icc (0 : ℝ) 1
    · simp only [extendUnitPotential, dite_eq_left ht]
      exact freeWaveSolution_eq_zero_outside_expanded_interval hR V hχ ⟨s,ht⟩ x hs
    · simp only [extendUnitPotential, dite_eq_right ht]
  rw [he.derivWithin_eq_of_nhds]
  change derivWithin (Function.const ℝ (0 : ℝ)) (Icc 0 1) t.val = 0
  simp only [derivWithin_const, Pi.zero_apply]

/-- At the unit endpoint the localized-data solution agrees with the unit-data
endpoint whenever its initial displacement is one on [−R,R]. -/
theorem localizedDisplacement_eq_unitEndpoint {R : ℝ} (hR : 0 < R)
    {V : UnitTime → ℝ → ℝ} {χ : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hV : Measurable (fun q : UnitTime × ℝ => V q.1 q.2))
    (hVB : ∀ s y, |V s y| ≤ B) (hχ : EqOn χ (fun _ => 1) (Icc (-R) R)) :
    freeWaveSolution R V (wavePositionFreeTerm R χ) (⟨1,by simp⟩ : UnitTime) 0 =
      deterministicWaveEndpoint R V (⟨1,by simp⟩ : UnitTime) 0 := by
  let t : UnitTime := ⟨1,by simp⟩
  have hχ' : EqOn χ (fun _ => 1) (Icc (0-R*t.val) (0+R*t.val)) := by
    simpa only [t, mul_one, zero_sub, zero_add] using hχ
  rw [freeWaveSolution_congr_displacement_on_cone hR V t 0 hχ']
  have hf : wavePositionFreeTerm R (fun _ => 1) = fun _ _ => 1 := by
    funext s y
    norm_num [wavePositionFreeTerm]
  rw [hf]
  exact (deterministicWaveEndpoint_eq_freeWaveSolution_one hR hB hV hVB t 0).symm

end SWEColored
