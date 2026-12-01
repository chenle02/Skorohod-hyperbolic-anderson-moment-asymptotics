module
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic
@[expose] public section
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
namespace SWERayleighPositivity
variable {X I : Type*} [MeasurableSpace X]
/-- Same actual integral/supremum as R4 Variational.rayleigh, written directly. -/
def spectral (μ : Measure X) (g : I → X → ℝ) (k : I → ℝ) (V : X → ℝ) : ℝ :=
  sSup (Set.range (fun i => (∫ x, V x * (g i x)^2 ∂μ) - k i))

def phi (μ : Measure X) (g : I → X → ℝ) (k : I → ℝ) (V : ℝ → X → ℝ) : ℝ :=
  ∫ t in Set.Icc (0:ℝ) 1, Real.sqrt (spectral μ g k (V t))

theorem broad_test_lower (μ : Measure X) (g : I → X → ℝ) (k : I → ℝ)
    (V : X → ℝ) (a b C σ ell0 : ℝ)
    (hσ : 0 < σ) (hC : 0 < C)
    (hg : ∀ i, (∫ x, (g i x)^2 ∂μ) = 1) (hk : ∀ i, 0 ≤ k i)
    (hInt : ∀ i, Integrable (fun x => V x * (g i x)^2) μ)
    (hb : BddAbove (Set.range (fun i => (∫ x, (σ * V x) * (g i x)^2 ∂μ) - k i)))
    (hwide : ∀ ell, ell0 ≤ ell → 0 < ell → ∃ i,
      a/ell ≤ (∫ x, V x * (g i x)^2 ∂μ) ∧ k i ≤ b/ell^2)
    (hell : ell0 ≤ C/σ) :
    (a/C-b/C^2)*σ^2 ≤ spectral μ g k (fun x => σ*V x) := by
  obtain ⟨i, hi, hki⟩ := hwide (C/σ) hell (div_pos hC hσ)
  have hs := le_csSup hb (Set.mem_range_self i)
  change (∫ x, (σ*V x)*(g i x)^2 ∂μ) - k i ≤ spectral μ g k (fun x => σ*V x) at hs
  have he : (∫ x, (σ*V x)*(g i x)^2 ∂μ) = σ * (∫ x, V x*(g i x)^2 ∂μ) := by
    simp only [mul_assoc, integral_const_mul]
  rw [he] at hs
  have hm := mul_le_mul_of_nonneg_left hi hσ.le
  have hid : σ*(a/(C/σ))-b/(C/σ)^2 = (a/C-b/C^2)*σ^2 := by
    field_simp
    <;> ring
  rw [← hid]
  linarith

theorem coefficient_pos (a b C : ℝ) (ha : 0 < a) (hb : 0 ≤ b)
    (hC : 0 < C) (hlarge : 2*b/a < C) : 0 < a/C-b/C^2 := by
  have h : 2*b < C*a := (div_lt_iff₀ ha).mp hlarge
  have hc : 0 < C^2 := sq_pos_of_pos hC
  apply sub_pos.mpr
  apply (div_lt_iff₀ hc).mpr
  have he : a/C*C^2 = a*C := by field_simp <;> ring
  rw [he]
  nlinarith

theorem phi_lower (μ : Measure X) (g : I → X → ℝ) (k : I → ℝ)
    (V : ℝ → X → ℝ) (c σ : ℝ) (hc : 0 ≤ c) (hσ : 0 ≤ σ)
    (hlower : ∀ t ∈ Set.Icc (0:ℝ) 1, c*σ^2 ≤ spectral μ g k (V t))
    (hInt : Integrable (fun t => Real.sqrt (spectral μ g k (V t))) (volume.restrict (Set.Icc (0:ℝ) 1))) :
    Real.sqrt c * σ ≤ phi μ g k V := by
  have hp : ∀ᵐ t ∂(volume.restrict (Set.Icc (0:ℝ) 1)),
      Real.sqrt c * σ ≤ Real.sqrt (spectral μ g k (V t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hs := Real.sqrt_le_sqrt (hlower t ht)
    simpa [Real.sqrt_mul hc, Real.sqrt_sq hσ] using hs
  have hi := integral_mono_ae (integrable_const (Real.sqrt c * σ)) hInt hp
  simpa [phi] using hi

theorem positive_objective (μ : Measure X) (g : I → X → ℝ) (k : I → ℝ)
    (V : ℝ → X → ℝ) (c σ cost : ℝ) (hc : 0 < c) (hσ : 0 < σ)
    (hsmall : σ*cost < 2*Real.sqrt c)
    (hlower : ∀ t ∈ Set.Icc (0:ℝ) 1, c*σ^2 ≤ spectral μ g k (V t))
    (hInt : Integrable (fun t => Real.sqrt (spectral μ g k (V t))) (volume.restrict (Set.Icc (0:ℝ) 1))) :
    0 < phi μ g k V - σ^2*cost/2 := by
  have h := phi_lower μ g k V c σ hc.le hσ.le hlower hInt
  have hm := mul_lt_mul_of_pos_left hsmall hσ
  nlinarith
theorem broad_positive_consumer (μ : Measure X) (g : I → X → ℝ) (k : I → ℝ)
    (V : ℝ → X → ℝ) (a b C σ ell0 cost : ℝ)
    (ha : 0 < a) (hb0 : 0 ≤ b) (hC : 0 < C) (hlarge : 2*b/a < C)
    (hσ : 0 < σ) (hell : ell0 ≤ C/σ)
    (hsmall : σ*cost < 2*Real.sqrt (a/C-b/C^2))
    (hg : ∀ i, (∫ x, (g i x)^2 ∂μ) = 1) (hk : ∀ i, 0 ≤ k i)
    (hInt : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ i, Integrable (fun x => V t x*(g i x)^2) μ)
    (hb : ∀ t ∈ Set.Icc (0:ℝ) 1, BddAbove (Set.range (fun i =>
      (∫ x, (σ*V t x)*(g i x)^2 ∂μ)-k i)))
    (hwide : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ ell, ell0 ≤ ell → 0 < ell → ∃ i,
      a/ell ≤ (∫ x, V t x*(g i x)^2 ∂μ) ∧ k i ≤ b/ell^2)
    (htime : Integrable (fun t => Real.sqrt (spectral μ g k (fun x => σ*V t x)))
      (volume.restrict (Set.Icc (0:ℝ) 1))) :
    (∀ t ∈ Set.Icc (0:ℝ) 1, (a/C-b/C^2)*σ^2 ≤ spectral μ g k (fun x => σ*V t x)) ∧
    Real.sqrt (a/C-b/C^2)*σ ≤ phi μ g k (fun t x => σ*V t x) ∧
    0 < phi μ g k (fun t x => σ*V t x) - σ^2*cost/2 := by
  have hc := coefficient_pos a b C ha hb0 hC hlarge
  have hl : ∀ t ∈ Set.Icc (0:ℝ) 1, (a/C-b/C^2)*σ^2 ≤ spectral μ g k (fun x => σ*V t x) := by
    intro t ht
    exact broad_test_lower μ g k (V t) a b C σ ell0 hσ hC hg hk (hInt t ht) (hb t ht) (hwide t ht) hell
  exact ⟨hl, phi_lower μ g k _ _ σ hc.le hσ.le hl htime,
    positive_objective μ g k _ _ σ cost hc hσ hsmall hl htime⟩
theorem exists_small_scale (C c ell0 cost : ℝ) (hC : 0 < C) (hc : 0 < c) :
    ∃ σ : ℝ, 0 < σ ∧ ell0 ≤ C/σ ∧ σ*cost < 2*Real.sqrt c := by
  let σ := min (C/(|ell0|+1)) (Real.sqrt c/(|cost|+1))
  have he : 0 < |ell0|+1 := by positivity
  have hd : 0 < |cost|+1 := by positivity
  have hr : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
  have hs : 0 < σ := lt_min (div_pos hC he) (div_pos hr hd)
  have h1 : σ*(|ell0|+1) ≤ C := (le_div_iff₀ he).mp (min_le_left _ _)
  have h2 : σ*(|cost|+1) ≤ Real.sqrt c := (le_div_iff₀ hd).mp (min_le_right _ _)
  have h3 := mul_le_mul_of_nonneg_left (le_abs_self ell0) hs.le
  have h4 := mul_le_mul_of_nonneg_left (le_abs_self cost) hs.le
  refine ⟨σ, hs, (le_div_iff₀ hs).mpr ?_, ?_⟩ <;> nlinarith

theorem exists_positive_objective (μ : Measure X) (g : I → X → ℝ) (k : I → ℝ)
    (V : ℝ → X → ℝ) (a b C ell0 cost : ℝ)
    (ha : 0 < a) (hb0 : 0 ≤ b) (hC : 0 < C) (hlarge : 2*b/a < C)
    (hg : ∀ i, (∫ x, (g i x)^2 ∂μ) = 1) (hk : ∀ i, 0 ≤ k i)
    (hInt : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ i, Integrable (fun x => V t x*(g i x)^2) μ)
    (hb : ∀ σ : ℝ, 0 < σ → ∀ t ∈ Set.Icc (0:ℝ) 1, BddAbove (Set.range (fun i =>
      (∫ x, (σ*V t x)*(g i x)^2 ∂μ)-k i)))
    (hwide : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ ell, ell0 ≤ ell → 0 < ell → ∃ i,
      a/ell ≤ (∫ x, V t x*(g i x)^2 ∂μ) ∧ k i ≤ b/ell^2)
    (htime : ∀ σ : ℝ, 0 < σ → Integrable
      (fun t => Real.sqrt (spectral μ g k (fun x => σ*V t x)))
      (volume.restrict (Set.Icc (0:ℝ) 1))) :
    ∃ σ : ℝ, 0 < σ ∧ 0 < phi μ g k (fun t x => σ*V t x) - σ^2*cost/2 := by
  have hc := coefficient_pos a b C ha hb0 hC hlarge
  obtain ⟨σ, hs, hell, hsmall⟩ := exists_small_scale C _ ell0 cost hC hc
  exact ⟨σ, hs, (broad_positive_consumer μ g k V a b C σ ell0 cost ha hb0 hC hlarge
    hs hell hsmall hg hk hInt (hb σ hs) hwide (htime σ hs)).2.2⟩
end SWERayleighPositivity
