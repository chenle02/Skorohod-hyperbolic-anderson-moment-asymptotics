module
public import SWEExactMomentsR6.PhysicalThreshold
import Mathlib.Tactic
set_option autoImplicit false
@[expose] public section
open Set Filter Topology
namespace SWER6Amplitude
open SWER6Limits

theorem physicalRadius_pos (θ κ δ t p : ℝ) (hθ : 0 < θ)
    (ht : 0 < t) (hp : 2 ≤ p) : 0 < physicalRadius θ κ δ t p := by
  have hp0 : 0 < p - 1 := by linarith
  exact Real.rpow_pos_of_pos (mul_pos hθ (mul_pos hp0 (Real.rpow_pos_of_pos ht δ))) _

theorem physicalRadius_power (θ κ δ t p : ℝ) (hθ : 0 < θ) (hκ : 0 < κ)
    (ht : 0 < t) (hp : 2 ≤ p) :
    physicalRadius θ κ δ t p ^ κ = θ * ((p - 1) * t ^ δ) := by
  have hp0 : 0 ≤ p - 1 := by linarith
  exact Real.rpow_inv_rpow (mul_nonneg hθ.le (mul_nonneg hp0 (Real.rpow_nonneg ht.le δ))) hκ.ne'

theorem amplitude_identity (θ α δ t p : ℝ) (hθ : 0 < θ) (hα : α < 3)
    (ht : 0 < t) (hp : 2 ≤ p) :
    Real.sqrt (θ * t ^ δ) * physicalRadius θ (3 - α) δ t p ^ (α / 2) =
      physicalRadius θ (3 - α) δ t p ^ (3 / 2 : ℝ) / Real.sqrt (p - 1) := by
  let R := physicalRadius θ (3 - α) δ t p
  have hR : 0 < R := physicalRadius_pos θ (3 - α) δ t p hθ ht hp
  have hκ : 0 < 3 - α := by linarith
  have hp0 : 0 < p - 1 := by linarith
  have hX : 0 ≤ θ * t ^ δ := mul_nonneg hθ.le (Real.rpow_nonneg ht.le δ)
  have hpower : R ^ (3 - α) = (θ * t ^ δ) * (p - 1) := by
    rw [physicalRadius_power θ (3 - α) δ t p hθ hκ ht hp]
    ring
  change Real.sqrt (θ * t ^ δ) * R ^ (α / 2) = R ^ (3 / 2 : ℝ) / Real.sqrt (p - 1)
  apply (eq_div_iff (ne_of_gt (Real.sqrt_pos.mpr hp0))).mpr
  calc
    (Real.sqrt (θ * t ^ δ) * R ^ (α / 2)) * Real.sqrt (p - 1)
        = (Real.sqrt (θ * t ^ δ) * Real.sqrt (p - 1)) * R ^ (α / 2) := by ring
    _ = Real.sqrt ((θ * t ^ δ) * (p - 1)) * R ^ (α / 2) := by rw [Real.sqrt_mul hX]
    _ = Real.sqrt (R ^ (3 - α)) * R ^ (α / 2) := by rw [hpower]
    _ = R ^ ((3 - α) / 2) * R ^ (α / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hR.le]
      congr 1
      ring
    _ = R ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_add hR]
      congr 1
      ring

theorem normalization_factor_required :
    ¬ (Real.sqrt ((1 / 4 : ℝ) * (1 : ℝ) ^ (1 : ℝ)) *
        physicalRadius (1 / 4) (3 - 1 / 2) 1 1 5 ^ ((1 / 2) / 2 : ℝ) =
        physicalRadius (1 / 4) (3 - 1 / 2) 1 1 5 ^ (3 / 2 : ℝ)) := by
  norm_num [physicalRadius, Real.sqrt_div]

/-- The one-dimensional wave kernel on the open cone. -/
noncomputable def waveKernel (R t x : ℝ) : ℝ := by
  classical
  exact if |x| < R * t then 1 / (2 * R) else 0

/-- The ordered product of wave kernels along the chain to the endpoint.
Each strict time inequality is imposed even when two spatial points coincide. -/
noncomputable def orderedWaveKernel {n : ℕ} (R : ℝ)
    (points : Fin n → ℝ × ℝ) (endpoint : ℝ × ℝ) : ℝ := by
  classical
  let q := Fin.snoc (α := fun _ => ℝ × ℝ) points endpoint
  exact if ∀ i : Fin n, 0 < (points i).1 ∧ (points i).1 < (q i.succ).1 then
    ∏ i : Fin n, waveKernel R ((q i.succ).1 - (points i).1) ((q i.succ).2 - (points i).2)
    else 0

/-- Positive time dilation and spatial recentering scale each cone factor by
the inverse wave speed. -/
theorem orderedWaveKernel_scale {n : ℕ} {R t x : ℝ} (hR : 0 < R) (ht : 0 < t)
    (points : Fin n → ℝ × ℝ) (hpoints : ∀ i, 0 < (points i).1) :
    orderedWaveKernel R (fun i => ((points i).1 / t, R * ((points i).2 - x) / t)) (1, 0) =
      R⁻¹ ^ n * orderedWaveKernel 1 points (t, x) := by
  classical
  let scale (p : ℝ × ℝ) : ℝ × ℝ := (p.1 / t, R * (p.2 - x) / t)
  change orderedWaveKernel R (fun i => scale (points i)) (1, 0) = _
  have hend : scale (t, x) = (1, 0) := by simp [scale, ht.ne']
  have hq : Fin.snoc (α := fun _ => ℝ × ℝ) (fun i => scale (points i)) (1, 0) =
      fun i => scale (Fin.snoc (α := fun _ => ℝ × ℝ) points (t, x) i) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.snoc_last] using hend.symm
    · simp only [Fin.snoc_castSucc]
  have horder :
      (∀ i : Fin n, 0 < (scale (points i)).1 ∧
        (scale (points i)).1 < (scale (Fin.snoc (α := fun _ => ℝ × ℝ) points (t, x) i.succ)).1) ↔
      (∀ i : Fin n, 0 < (points i).1 ∧ (points i).1 < (Fin.snoc (α := fun _ => ℝ × ℝ) points (t, x) i.succ).1) := by
    simp [scale, hpoints, ht, div_lt_div_iff_of_pos_right ht]
  have hfactor (p q : ℝ × ℝ) :
      waveKernel R ((scale q).1 - (scale p).1) ((scale q).2 - (scale p).2) =
        R⁻¹ * waveKernel 1 (q.1 - p.1) (q.2 - p.2) := by
    have hx : (scale q).2 - (scale p).2 = (R / t) * (q.2 - p.2) := by
      dsimp [scale]
      ring
    have ht' : R * ((scale q).1 - (scale p).1) = (R / t) * (q.1 - p.1) := by
      dsimp [scale]
      ring
    unfold waveKernel
    simp only [hx, ht', abs_mul, abs_of_pos (div_pos hR ht),
      mul_lt_mul_iff_right₀ (div_pos hR ht), one_mul]
    split
    · field_simp
    · simp
  unfold orderedWaveKernel
  rw [hq, if_congr horder rfl rfl]
  by_cases ho : ∀ i : Fin n, 0 < (points i).1 ∧
      (points i).1 < (Fin.snoc (α := fun _ => ℝ × ℝ) points (t, x) i.succ).1
  · simp only [ite_eq_left ho, hfactor, Finset.prod_mul_distrib, Fin.prod_const]
  · simp only [ite_eq_right ho, mul_zero]

end SWER6Amplitude
