module
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith

set_option autoImplicit false
@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped MeasureTheory
namespace SWEExactMomentsR4.Variational

variable {X I : Type*} [MeasurableSpace X]

/-- Actual potential integral minus the named kinetic energy of one test. -/
def form (mu : Measure X) (g : X → ℝ) (kinetic : ℝ) (V : X → ℝ) : ℝ :=
  (∫ x, V x * (g x) ^ 2 ∂mu) - kinetic

/-- The actual real supremum over the indexed normalized test family.
The theorems establish boundedness and require a nonempty family. -/
def rayleigh (mu : Measure X) (g : I → X → ℝ) (kinetic : I → ℝ) (V : X → ℝ) : ℝ :=
  sSup (Set.range (fun i => form mu (g i) (kinetic i) V))

/-- L2 tests and bounded measurable potentials give meaningful integrals and
the normalized variational upper bound; integrability is derived. -/
theorem form_integrable_le (mu : Measure X) (g V : X → ℝ) (kinetic B : ℝ)
    (hg : MemLp g 2 mu) (hnorm : (∫ x, (g x) ^ 2 ∂mu) = 1)
    (hV : AEStronglyMeasurable V mu) (hbound : ∀ᵐ x ∂mu, |V x| ≤ B) :
    Integrable (fun x => V x * (g x) ^ 2) mu ∧ form mu g kinetic V ≤ B - kinetic := by
  have hsq := hg.integrable_sq
  have hprod : Integrable (fun x => V x * (g x) ^ 2) mu :=
    hsq.bdd_mul hV (hbound.mono (fun x hx => by simpa only [Real.norm_eq_abs] using hx))
  have hpoint : ∀ᵐ x ∂mu, V x * (g x) ^ 2 ≤ B * (g x) ^ 2 :=
    hbound.mono (fun x hx => mul_le_mul_of_nonneg_right ((le_abs_self _).trans hx) (sq_nonneg _))
  have hi := integral_mono_ae hprod (hsq.const_mul B) hpoint
  rw [integral_const_mul, hnorm, mul_one] at hi
  refine ⟨hprod, ?_⟩
  dsimp [form]
  linarith

/-- Nonnegative kinetic energy makes the actual form range bounded above. -/
theorem forms_bddAbove (mu : Measure X) (g : I → X → ℝ) (kinetic : I → ℝ)
    (V : X → ℝ) (B : ℝ)
    (hg : ∀ i, MemLp (g i) 2 mu) (hnorm : ∀ i, (∫ x, (g i x) ^ 2 ∂mu) = 1)
    (hkinetic : ∀ i, 0 ≤ kinetic i)
    (hV : AEStronglyMeasurable V mu) (hbound : ∀ᵐ x ∂mu, |V x| ≤ B) :
    BddAbove (Set.range (fun i => form mu (g i) (kinetic i) V)) := by
  refine ⟨B, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact ((form_integrable_le mu (g i) V (kinetic i) B (hg i) (hnorm i) hV hbound).2).trans
    (sub_le_self B (hkinetic i))

/-- The supremum is bounded by the common potential bound. -/
theorem rayleigh_le [Nonempty I] (mu : Measure X) (g : I → X → ℝ) (kinetic : I → ℝ)
    (V : X → ℝ) (B : ℝ)
    (hg : ∀ i, MemLp (g i) 2 mu) (hnorm : ∀ i, (∫ x, (g i x) ^ 2 ∂mu) = 1)
    (hkinetic : ∀ i, 0 ≤ kinetic i)
    (hV : AEStronglyMeasurable V mu) (hbound : ∀ᵐ x ∂mu, |V x| ≤ B) :
    rayleigh mu g kinetic V ≤ B := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨i, rfl⟩
  exact ((form_integrable_le mu (g i) V (kinetic i) B (hg i) (hnorm i) hV hbound).2).trans
    (sub_le_self B (hkinetic i))

/-- Compare the actual weighted integrals of two potentials on the same test. -/
theorem form_le_add_of_ae_sub_le (mu : Measure X) (g V W : X → ℝ)
    (kinetic BV BW d : ℝ)
    (hg : MemLp g 2 mu) (hnorm : (∫ x, (g x) ^ 2 ∂mu) = 1)
    (hV : AEStronglyMeasurable V mu) (hVB : ∀ᵐ x ∂mu, |V x| ≤ BV)
    (hW : AEStronglyMeasurable W mu) (hWB : ∀ᵐ x ∂mu, |W x| ≤ BW)
    (hsub : ∀ᵐ x ∂mu, V x - W x ≤ d) :
    form mu g kinetic V ≤ form mu g kinetic W + d := by
  have hVi := (form_integrable_le mu g V kinetic BV hg hnorm hV hVB).1
  have hWi := (form_integrable_le mu g W kinetic BW hg hnorm hW hWB).1
  have hdi := hg.integrable_sq.const_mul d
  have hp : ∀ᵐ x ∂mu, V x * (g x) ^ 2 ≤ W x * (g x) ^ 2 + d * (g x) ^ 2 := by
    apply hsub.mono
    intro x hx
    have hm := mul_le_mul_of_nonneg_right hx (sq_nonneg (g x))
    nlinarith
  have hi := integral_mono_ae hVi (hWi.add hdi) hp
  simp only [Pi.add_apply] at hi
  rw [integral_add hWi hdi, integral_const_mul, hnorm, mul_one] at hi
  dsimp [form]
  linarith

/-- One-sided variational comparison, with actual supremum boundedness derived
from bounded potentials and nonnegative kinetic energy. -/
theorem rayleigh_le_add_of_ae_sub_le [Nonempty I]
    (mu : Measure X) (g : I → X → ℝ) (kinetic : I → ℝ) (V W : X → ℝ) (BV BW d : ℝ)
    (hg : ∀ i, MemLp (g i) 2 mu) (hnorm : ∀ i, (∫ x, (g i x) ^ 2 ∂mu) = 1)
    (hkinetic : ∀ i, 0 ≤ kinetic i)
    (hV : AEStronglyMeasurable V mu) (hVB : ∀ᵐ x ∂mu, |V x| ≤ BV)
    (hW : AEStronglyMeasurable W mu) (hWB : ∀ᵐ x ∂mu, |W x| ≤ BW)
    (hsub : ∀ᵐ x ∂mu, V x - W x ≤ d) :
    rayleigh mu g kinetic V ≤ rayleigh mu g kinetic W + d := by
  have hbW := forms_bddAbove mu g kinetic W BW hg hnorm hkinetic hW hWB
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨i, rfl⟩
  exact (form_le_add_of_ae_sub_le mu (g i) V W (kinetic i) BV BW d
    (hg i) (hnorm i) hV hVB hW hWB hsub).trans
    (add_le_add (le_csSup hbW (Set.mem_range_self i)) le_rfl)

/-- The spectral Lipschitz bound is derived from integral and supremum
comparison, not assumed as a property of a spectral function. -/
theorem rayleigh_lipschitz [Nonempty I]
    (mu : Measure X) (g : I → X → ℝ) (kinetic : I → ℝ) (V W : X → ℝ) (BV BW d : ℝ)
    (hg : ∀ i, MemLp (g i) 2 mu) (hnorm : ∀ i, (∫ x, (g i x) ^ 2 ∂mu) = 1)
    (hkinetic : ∀ i, 0 ≤ kinetic i)
    (hV : AEStronglyMeasurable V mu) (hVB : ∀ᵐ x ∂mu, |V x| ≤ BV)
    (hW : AEStronglyMeasurable W mu) (hWB : ∀ᵐ x ∂mu, |W x| ≤ BW)
    (hdiff : ∀ᵐ x ∂mu, |V x - W x| ≤ d) :
    |rayleigh mu g kinetic V - rayleigh mu g kinetic W| ≤ d := by
  have hVW := rayleigh_le_add_of_ae_sub_le mu g kinetic V W BV BW d hg hnorm hkinetic
    hV hVB hW hWB (hdiff.mono (fun _ h => (abs_le.mp h).2))
  have hWV := rayleigh_le_add_of_ae_sub_le mu g kinetic W V BW BV d hg hnorm hkinetic
    hW hWB hV hVB (hdiff.mono (fun _ h => by have hh := (abs_le.mp h).1; linarith))
  apply abs_le.mpr
  constructor <;> linarith

/-- Whole-line nonnegativity uses actual low-kinetic tests. This premise is
not available for a fixed Dirichlet interval and is not silently dropped. -/
theorem rayleigh_nonneg [Nonempty I]
    (mu : Measure X) (g : I → X → ℝ) (kinetic : I → ℝ) (V : X → ℝ) (B : ℝ)
    (hg : ∀ i, MemLp (g i) 2 mu) (hnorm : ∀ i, (∫ x, (g i x) ^ 2 ∂mu) = 1)
    (hkinetic : ∀ i, 0 ≤ kinetic i)
    (hsmall : ∀ epsilon : ℝ, 0 < epsilon → ∃ i, kinetic i ≤ epsilon)
    (hV : AEStronglyMeasurable V mu) (hVB : ∀ᵐ x ∂mu, |V x| ≤ B)
    (hVnonneg : ∀ᵐ x ∂mu, 0 ≤ V x) :
    0 ≤ rayleigh mu g kinetic V := by
  have hb := forms_bddAbove mu g kinetic V B hg hnorm hkinetic hV hVB
  by_contra hneg
  have hn : rayleigh mu g kinetic V < 0 := lt_of_not_ge hneg
  obtain ⟨i, hi⟩ := hsmall (-rayleigh mu g kinetic V / 2) (by linarith)
  have hp : 0 ≤ ∫ x, V x * (g i x) ^ 2 ∂mu :=
    integral_nonneg_of_ae (hVnonneg.mono (fun x hx => mul_nonneg hx (sq_nonneg _)))
  have hs := le_csSup hb (Set.mem_range_self i)
  change form mu (g i) (kinetic i) V ≤ rayleigh mu g kinetic V at hs
  dsimp [form] at hs
  linarith

/-- Zero-potential calibration, with the low-kinetic hypothesis retained. -/
theorem rayleigh_zero [Nonempty I]
    (mu : Measure X) (g : I → X → ℝ) (kinetic : I → ℝ)
    (hg : ∀ i, MemLp (g i) 2 mu) (hnorm : ∀ i, (∫ x, (g i x) ^ 2 ∂mu) = 1)
    (hkinetic : ∀ i, 0 ≤ kinetic i)
    (hsmall : ∀ epsilon : ℝ, 0 < epsilon → ∃ i, kinetic i ≤ epsilon) :
    rayleigh mu g kinetic (fun _ => 0) = 0 := by
  apply le_antisymm
  · exact rayleigh_le mu g kinetic (fun _ => 0) 0 hg hnorm hkinetic
      aestronglyMeasurable_const (Filter.Eventually.of_forall (fun _ => by simp))
  · exact rayleigh_nonneg mu g kinetic (fun _ => 0) 0 hg hnorm hkinetic hsmall
      aestronglyMeasurable_const (Filter.Eventually.of_forall (fun _ => by simp))
      (Filter.Eventually.of_forall (fun _ => le_rfl))

/-- The lower-block square-root approximation retains the positive part of
an arbitrary beta; beta is allowed to be negative. -/
theorem sqrt_positive_part_lower (x beta error : ℝ)
    (hx : 0 ≤ x) (he : 0 ≤ error) (happrox : x ≤ beta + error) :
    Real.sqrt x - Real.sqrt error ≤ Real.sqrt (max beta 0) := by
  have hmax : 0 ≤ max beta 0 := le_max_right _ _
  have hs : x ≤ (Real.sqrt (max beta 0) + Real.sqrt error) ^ 2 := by
    rw [add_sq, Real.sq_sqrt hmax, Real.sq_sqrt he]
    nlinarith [le_max_left beta 0,
      mul_nonneg (Real.sqrt_nonneg (max beta 0)) (Real.sqrt_nonneg error)]
  have hsq : (Real.sqrt x) ^ 2 ≤
      (Real.sqrt (max beta 0) + Real.sqrt error) ^ 2 := by
    rwa [Real.sq_sqrt hx]
  have hroot := (sq_le_sq₀ (Real.sqrt_nonneg x)
    (add_nonneg (Real.sqrt_nonneg (max beta 0)) (Real.sqrt_nonneg error))).1 hsq
  linarith

/-- Square-root continuity for the actual Rayleigh suprema, with integral
perturbation and whole-line nonnegativity both derived from their inputs. -/
theorem rayleigh_sqrt_lipschitz [Nonempty I]
    (mu : Measure X) (g : I → X → ℝ) (kinetic : I → ℝ) (V W : X → ℝ) (BV BW d : ℝ)
    (hd : 0 ≤ d)
    (hg : ∀ i, MemLp (g i) 2 mu) (hnorm : ∀ i, (∫ x, (g i x) ^ 2 ∂mu) = 1)
    (hkinetic : ∀ i, 0 ≤ kinetic i)
    (hsmall : ∀ epsilon : ℝ, 0 < epsilon → ∃ i, kinetic i ≤ epsilon)
    (hV : AEStronglyMeasurable V mu) (hVB : ∀ᵐ x ∂mu, |V x| ≤ BV)
    (hVnonneg : ∀ᵐ x ∂mu, 0 ≤ V x)
    (hW : AEStronglyMeasurable W mu) (hWB : ∀ᵐ x ∂mu, |W x| ≤ BW)
    (hWnonneg : ∀ᵐ x ∂mu, 0 ≤ W x)
    (hdiff : ∀ᵐ x ∂mu, |V x - W x| ≤ d) :
    |Real.sqrt (rayleigh mu g kinetic V) - Real.sqrt (rayleigh mu g kinetic W)| ≤ Real.sqrt d := by
  have hL := rayleigh_lipschitz mu g kinetic V W BV BW d hg hnorm hkinetic hV hVB hW hWB hdiff
  have hLV := rayleigh_nonneg mu g kinetic V BV hg hnorm hkinetic hsmall hV hVB hVnonneg
  have hLW := rayleigh_nonneg mu g kinetic W BW hg hnorm hkinetic hsmall hW hWB hWnonneg
  have hVW := sqrt_positive_part_lower (rayleigh mu g kinetic V) (rayleigh mu g kinetic W)
    d hLV hd (by have h := (abs_le.mp hL).2; linarith)
  have hWV := sqrt_positive_part_lower (rayleigh mu g kinetic W) (rayleigh mu g kinetic V)
    d hLW hd (by have h := (abs_le.mp hL).1; linarith)
  rw [max_eq_left hLW] at hVW
  rw [max_eq_left hLV] at hWV
  apply abs_le.mpr
  constructor <;> linarith

end SWEExactMomentsR4.Variational
