module
public import SWEExactMomentsR4.Variational
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic.Ring

set_option autoImplicit false
@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace SWEExactMomentsR4.Partition

/-- A finite upper step-rate bound against the actual integral, with its full
interval-length error. Degenerate blocks and an empty partition are allowed. -/
theorem weighted_upper_integral
    (n : ℕ) (a rate : ℕ → ℝ) (f : ℝ → ℝ) (delta : ℝ)
    (horder : ∀ i < n, a i ≤ a (i + 1))
    (hf : ∀ i < n, IntervalIntegrable f volume (a i) (a (i + 1)))
    (hbound : ∀ i < n, ∀ s ∈ Icc (a i) (a (i + 1)), rate i ≤ f s + delta) :
    (∑ i ∈ Finset.range n, (a (i + 1) - a i) * rate i) ≤
      (∫ s in a 0..a n, f s) + delta * (a n - a 0) := by
  have hblock (i : ℕ) (hi : i < n) :
      (a (i + 1) - a i) * rate i ≤
        (∫ s in a i..a (i + 1), f s) + (a (i + 1) - a i) * delta := by
    have h := intervalIntegral.integral_mono_on (f := fun _ : ℝ => rate i)
      (g := fun s => f s + delta) (horder i hi) intervalIntegrable_const
      ((hf i hi).add intervalIntegrable_const) (hbound i hi)
    rw [intervalIntegral.integral_add (hf i hi) intervalIntegrable_const] at h
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using h
  have hconst : (∑ i ∈ Finset.range n, (a (i + 1) - a i) * delta) =
      (a n - a 0) * delta := by
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using
      (intervalIntegral.sum_integral_adjacent_intervals (a := a) (n := n)
        (f := fun _ : ℝ => delta) (μ := volume) (fun _ _ => intervalIntegrable_const))
  calc
    (∑ i ∈ Finset.range n, (a (i + 1) - a i) * rate i) ≤
        ∑ i ∈ Finset.range n, ((∫ s in a i..a (i + 1), f s) +
          (a (i + 1) - a i) * delta) :=
      Finset.sum_le_sum (fun i hi => hblock i (Finset.mem_range.mp hi))
    _ = (∑ i ∈ Finset.range n, ∫ s in a i..a (i + 1), f s) +
        ∑ i ∈ Finset.range n, (a (i + 1) - a i) * delta := Finset.sum_add_distrib
    _ = (∫ s in a 0..a n, f s) + delta * (a n - a 0) := by
      rw [intervalIntegral.sum_integral_adjacent_intervals hf, hconst]
      ring

/-- Finite lower step rates bound the actual integral minus the full
length-weighted error. No asymptotic or uniform-rate premise is assumed. -/
theorem integral_lower_weighted
    (n : ℕ) (a rate : ℕ → ℝ) (f : ℝ → ℝ) (delta : ℝ)
    (horder : ∀ i < n, a i ≤ a (i + 1))
    (hf : ∀ i < n, IntervalIntegrable f volume (a i) (a (i + 1)))
    (hbound : ∀ i < n, ∀ s ∈ Icc (a i) (a (i + 1)), f s - delta ≤ rate i) :
    (∫ s in a 0..a n, f s) - delta * (a n - a 0) ≤
      ∑ i ∈ Finset.range n, (a (i + 1) - a i) * rate i := by
  have h := weighted_upper_integral n a (fun i => -rate i) (fun s => -f s) delta horder
    (fun i hi => (hf i hi).neg) (by intro i hi s hs; have hh := hbound i hi s hs; linarith)
  simp only [mul_neg, Finset.sum_neg_distrib, intervalIntegral.integral_neg] at h
  linarith

/-- Upper frozen spectral rates versus the actual time integral. The error
sqrt(2omega+eta) is derived on each block using the square-root comparison. -/
theorem upper_spectral_integral
    (n : ℕ) (a frozen : ℕ → ℝ) (lam : ℝ → ℝ) (eta omega : ℝ)
    (heta : 0 ≤ eta) (homega : 0 ≤ omega)
    (horder : ∀ i < n, a i ≤ a (i + 1))
    (hf : ∀ i < n, IntervalIntegrable (fun s => Real.sqrt (lam s)) volume (a i) (a (i + 1)))
    (hfrozen : ∀ i < n, 0 ≤ frozen i)
    (hlam : ∀ i < n, ∀ s ∈ Icc (a i) (a (i + 1)), 0 ≤ lam s)
    (hcompare : ∀ i < n, ∀ s ∈ Icc (a i) (a (i + 1)), frozen i ≤ lam s + 2 * omega) :
    (∑ i ∈ Finset.range n, (a (i + 1) - a i) * Real.sqrt (frozen i + eta)) ≤
      (∫ s in a 0..a n, Real.sqrt (lam s)) + Real.sqrt (2 * omega + eta) * (a n - a 0) := by
  apply weighted_upper_integral n a (fun i => Real.sqrt (frozen i + eta))
    (fun s => Real.sqrt (lam s)) (Real.sqrt (2 * omega + eta)) horder hf
  intro i hi s hs
  have h := Variational.sqrt_positive_part_lower (frozen i + eta) (lam s) (2 * omega + eta)
    (add_nonneg (hfrozen i hi) heta) (by linarith) (by have hh := hcompare i hi s hs; linarith)
  rw [max_eq_left (hlam i hi s hs)] at h
  linarith

/-- Lower interval spectral rates versus the actual time integral. beta may
be negative, and the sqrt(epsilon+2omega) error is retained with total length. -/
theorem lower_spectral_integral
    (n : ℕ) (a beta : ℕ → ℝ) (lam : ℝ → ℝ) (epsilon omega : ℝ)
    (hepsilon : 0 ≤ epsilon) (homega : 0 ≤ omega)
    (horder : ∀ i < n, a i ≤ a (i + 1))
    (hf : ∀ i < n, IntervalIntegrable (fun s => Real.sqrt (lam s)) volume (a i) (a (i + 1)))
    (hlam : ∀ i < n, ∀ s ∈ Icc (a i) (a (i + 1)), 0 ≤ lam s)
    (hcompare : ∀ i < n, ∀ s ∈ Icc (a i) (a (i + 1)), lam s ≤ beta i + epsilon + 2 * omega) :
    (∫ s in a 0..a n, Real.sqrt (lam s)) - Real.sqrt (epsilon + 2 * omega) * (a n - a 0) ≤
      ∑ i ∈ Finset.range n, (a (i + 1) - a i) * Real.sqrt (max (beta i) 0) := by
  apply integral_lower_weighted n a (fun i => Real.sqrt (max (beta i) 0))
    (fun s => Real.sqrt (lam s)) (Real.sqrt (epsilon + 2 * omega)) horder hf
  intro i hi s hs
  exact Variational.sqrt_positive_part_lower (lam s) (beta i) (epsilon + 2 * omega)
    (hlam i hi s hs) (by linarith) (by have hh := hcompare i hi s hs; linarith)

end SWEExactMomentsR4.Partition
