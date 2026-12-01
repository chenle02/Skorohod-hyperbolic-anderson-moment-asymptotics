module

public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter
open scoped Topology ENNReal
namespace SWEExactMomentsR3.Modification
variable {T Ω : Type*} [MeasurableSpace T] [MeasurableSpace Ω] {μ : Measure Ω}

/-- Summable squared errors imply almost-everywhere convergence, on any measure
space. The ENNReal premise cannot be satisfied by a totalized divergent integral. -/
theorem ae_tendsto_of_sq_lintegral
    (v : ℕ → Ω → ℝ) (u : Ω → ℝ)
    (hv : ∀ n, Measurable (v n)) (hu : Measurable u)
    (hsum : (∑' n, ∫⁻ ω, ENNReal.ofReal (‖v n ω - u ω‖ ^ 2) ∂μ) ≠ ∞) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => v n ω) atTop (𝓝 (u ω)) := by
  let e : ℕ → Ω → ℝ := fun n ω => ‖v n ω - u ω‖ ^ 2
  have he (n : ℕ) : Measurable (e n) := ((hv n).sub hu).norm.pow_const 2
  have he0 (n : ℕ) (ω : Ω) : 0 ≤ e n ω := sq_nonneg _
  have hefin : (∫⁻ ω, ∑' n, ‖e n ω‖ₑ ∂μ) ≠ ∞ := by
    rw [lintegral_tsum (fun n => (he n).enorm.aemeasurable)]
    simpa only [Real.enorm_eq_ofReal (he0 _ _)] using hsum
  have hae := ae_lt_top (Measurable.tsum (fun n => (he n).enorm)) hefin
  filter_upwards [hae] with ω hω
  have hz := (tsum_enorm_ne_top_iff_summable_norm.1 hω.ne).tendsto_atTop_zero
  have hs := hz.sqrt
  simp only [Real.norm_of_nonneg (he0 _ _)] at hs
  dsimp [e] at hs
  simp only [Real.sqrt_sq (abs_nonneg _), Real.sqrt_zero] at hs
  apply tendsto_iff_norm_sub_tendsto_zero.2
  simpa only [Real.norm_eq_abs] using hs

/-- One global pointwise limit, explicitly zero at nonconvergent points. -/
noncomputable def zeroLimit (v : ℕ → T → ℝ) (t : T) : ℝ := by
  classical
  exact if ∃ c : ℝ, Tendsto (fun n => v n t) atTop (𝓝 c)
    then limUnder atTop (fun n => v n t) else 0

/-- The fallback limit is measurable even where the sequence does not converge. -/
theorem measurable_zeroLimit (v : ℕ → T → ℝ) (hv : ∀ n, Measurable (v n)) :
    Measurable (zeroLimit v) := by
  classical
  have hconv := StronglyMeasurable.measurableSet_exists_tendsto
    (l := atTop) (fun n => (hv n).stronglyMeasurable)
  have hlim := StronglyMeasurable.limUnder
    (l := atTop) (fun n => (hv n).stronglyMeasurable)
  exact Measurable.ite hconv hlim.measurable measurable_const

/-- Summable squared errors construct a jointly measurable modification.
The almost-everywhere quantifier remains inside each fixed parameter. -/
theorem zeroLimit_modification
    (v : ℕ → T × Ω → ℝ) (u : T → Ω → ℝ)
    (hv : ∀ n, Measurable (v n)) (hu : ∀ t, Measurable (u t))
    (hsum : ∀ t, (∑' n, ∫⁻ ω, ENNReal.ofReal (‖v n (t,ω) - u t ω‖ ^ 2) ∂μ) ≠ ∞) :
    Measurable (zeroLimit v) ∧ ∀ t, (fun ω => zeroLimit v (t,ω)) =ᵐ[μ] u t := by
  refine ⟨measurable_zeroLimit v hv, ?_⟩
  intro t
  have hae := ae_tendsto_of_sq_lintegral (fun n ω => v n (t,ω)) (u t)
    (fun n => (hv n).comp measurable_prodMk_left) (hu t) (hsum t)
  filter_upwards [hae] with ω hω
  classical
  dsimp [zeroLimit]
  rw [ite_eq_left ⟨u t ω, hω⟩]
  exact hω.limUnder_eq

/-- Real L2 input interface; integrability is explicit before using real integrals. -/
theorem zeroLimit_modification_L2
    (v : ℕ → T × Ω → ℝ) (u : T → Ω → ℝ)
    (hv : ∀ n, Measurable (v n)) (hu : ∀ t, Measurable (u t))
    (hint : ∀ t n, Integrable (fun ω => ‖v n (t,ω) - u t ω‖ ^ 2) μ)
    (hsum : ∀ t, Summable (fun n => ∫ ω, ‖v n (t,ω) - u t ω‖ ^ 2 ∂μ)) :
    Measurable (zeroLimit v) ∧ ∀ t, (fun ω => zeroLimit v (t,ω)) =ᵐ[μ] u t := by
  apply zeroLimit_modification v u hv hu
  intro t
  have heq : (∑' n, ∫⁻ ω, ENNReal.ofReal (‖v n (t,ω) - u t ω‖ ^ 2) ∂μ) =
      ENNReal.ofReal (∑' n, ∫ ω, ‖v n (t,ω) - u t ω‖ ^ 2 ∂μ) := by
    calc
      _ = ∑' n, ENNReal.ofReal (∫ ω, ‖v n (t,ω) - u t ω‖ ^ 2 ∂μ) := by
        apply tsum_congr
        intro n
        exact (ofReal_integral_eq_lintegral_ofReal (hint t n)
          (ae_of_all _ (fun ω => sq_nonneg _))).symm
      _ = _ := (ENNReal.ofReal_tsum_of_nonneg
        (fun n => integral_nonneg (fun ω => sq_nonneg _)) (hsum t)).symm
  rw [heq]
  exact ENNReal.ofReal_ne_top

/-- Countable-index measurable grids give jointly measurable approximants. -/
theorem measurable_countable_grid {I : Type*} [MeasurableSpace I]
    [Countable I] [MeasurableSingletonClass I]
    (q : T → I) (hq : Measurable q) (X : I → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) :
    Measurable (fun p : T × Ω => X (q p.1) p.2) := by
  have hpair : Measurable (fun p : I × Ω => X p.1 p.2) :=
    measurable_from_prod_countable_right hX
  exact hpair.comp ((hq.comp measurable_fst).prodMk measurable_snd)

/-- Actual grid-to-joint-version consumer, with summable L2 approximation error. -/
theorem countable_grid_modification {I : Type*} [MeasurableSpace I]
    [Countable I] [MeasurableSingletonClass I]
    (q : ℕ → T → I) (hq : ∀ n, Measurable (q n))
    (X : I → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (u : T → Ω → ℝ) (hu : ∀ t, Measurable (u t))
    (hint : ∀ t n, Integrable (fun ω => ‖X (q n t) ω - u t ω‖ ^ 2) μ)
    (hsum : ∀ t, Summable (fun n => ∫ ω, ‖X (q n t) ω - u t ω‖ ^ 2 ∂μ)) :
    Measurable (zeroLimit (fun n (p : T × Ω) => X (q n p.1) p.2)) ∧
    ∀ t, (fun ω => zeroLimit (fun n (p : T × Ω) => X (q n p.1) p.2) (t,ω)) =ᵐ[μ] u t := by
  exact zeroLimit_modification_L2 (fun n (p : T × Ω) => X (q n p.1) p.2) u
    (fun n => measurable_countable_grid (q n) (hq n) X hX) hu hint hsum

/-- A continuous map on a space with a dense sequence admits Borel countable
selectors with any prescribed positive error, globally in the parameter. -/
theorem measurable_dense_selector [TopologicalSpace T] [OpensMeasurableSpace T]
    {E : Type*} [NormedAddCommGroup E]
    (F : T → E) (hF : Continuous F) (d : ℕ → T) (hd : DenseRange d)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ q : T → ℕ, Measurable q ∧ ∀ t, ‖F (d (q t)) - F t‖ < ε := by
  classical
  have hcover (t : T) : ∃ i, ‖F (d i) - F t‖ < ε := by
    have ho : IsOpen {s : T | ‖F s - F t‖ < ε} :=
      isOpen_lt (hF.sub continuous_const).norm continuous_const
    have hm : t ∈ {s : T | ‖F s - F t‖ < ε} := by simpa using hε
    exact hd.exists_mem_open ho ⟨t, hm⟩
  refine ⟨fun t => Nat.find (hcover t), ?_, fun t => Nat.find_spec (hcover t)⟩
  apply measurable_find hcover
  intro i
  exact (isOpen_lt (continuous_const.sub hF).norm continuous_const).measurableSet

/-- A process continuous as an L2-valued map on a parameter space with a dense
sequence has a jointly measurable modification, with equality AE at each parameter. -/
theorem continuous_L2_modification [TopologicalSpace T] [OpensMeasurableSpace T]
    (u : T → Ω → ℝ) (hu : ∀ t, Measurable (u t))
    (hL2 : ∀ t, MemLp (u t) 2 μ)
    (hc : Continuous (fun t => (hL2 t).toLp (u t)))
    (d : ℕ → T) (hd : DenseRange d) :
    ∃ U : T × Ω → ℝ, Measurable U ∧ ∀ t, (fun ω => U (t,ω)) =ᵐ[μ] u t := by
  let F : T → Lp ℝ 2 μ := fun t => (hL2 t).toLp (u t)
  have henergy (s t : T) : (∫ ω, ‖u s ω - u t ω‖ ^ 2 ∂μ) = ‖F s - F t‖ ^ 2 := by
    change _ = ‖(hL2 s).toLp (u s) - (hL2 t).toLp (u t)‖ ^ 2
    rw [← MemLp.toLp_sub (hL2 s) (hL2 t), ← real_inner_self_eq_norm_sq,
      L2.inner_def]
    apply integral_congr_ae
    filter_upwards [((hL2 s).sub (hL2 t)).coeFn_toLp] with ω hω
    rw [hω]
    exact (real_inner_self_eq_norm_sq _).symm
  have hselectors (n : ℕ) : ∃ q : T → ℕ, Measurable q ∧
      ∀ t, ‖F (d (q t)) - F t‖ < (1/2 : ℝ)^n :=
    measurable_dense_selector F hc d hd _ (pow_pos (by norm_num) _)
  choose q hq hqe using hselectors
  have hi (t : T) (n : ℕ) : Integrable (fun ω => ‖u (d (q n t)) ω - u t ω‖^2) μ := by
    exact (memLp_two_iff_integrable_sq_norm
      (((hu (d (q n t))).sub (hu t)).stronglyMeasurable.aestronglyMeasurable)).1
      ((hL2 (d (q n t))).sub (hL2 t))
  have hb (t : T) (n : ℕ) :
      (∫ ω, ‖u (d (q n t)) ω - u t ω‖^2 ∂μ) ≤ (1/4 : ℝ)^n := by
    rw [henergy]
    calc
      _ ≤ ((1/2 : ℝ)^n)^2 := (sq_le_sq₀ (norm_nonneg _)
        (pow_nonneg (by norm_num) _)).2 (hqe n t).le
      _ = _ := by rw [← pow_mul, Nat.mul_comm n 2, pow_mul]; norm_num
  have hs (t : T) : Summable (fun n => ∫ ω, ‖u (d (q n t)) ω - u t ω‖^2 ∂μ) := by
    apply Summable.of_nonneg_of_le (fun n => integral_nonneg (fun ω => sq_nonneg _)) (hb t)
    exact summable_geometric_of_norm_lt_one (by norm_num : ‖(1/4 : ℝ)‖ < 1)
  exact ⟨zeroLimit (fun n (p : T × Ω) => u (d (q n p.1)) p.2),
    countable_grid_modification q hq (fun i => u (d i)) (fun i => hu (d i)) u hu hi hs⟩

end SWEExactMomentsR3.Modification
