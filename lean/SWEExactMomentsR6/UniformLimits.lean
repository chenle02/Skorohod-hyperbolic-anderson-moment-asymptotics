module
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic
set_option autoImplicit false
@[expose] public section
open Set Filter Topology
namespace SWER6Limits
variable {A : Type*}
noncomputable def objectiveSup (J : A → ℝ) : ℝ := sSup (Set.range J)

theorem objective_le_of_rates (J : A → ℝ) (l : ℝ → A → ℝ) (m : ℝ → ℝ) (C : ℝ)
    (hlim : ∀ f, Tendsto (fun R => l R f) atTop (𝓝 (J f)))
    (hcompare : ∀ f, ∀ᶠ R in atTop, l R f ≤ m R)
    (hrough : ∀ᶠ R in atTop, m R ≤ C) : ∀ f, J f ≤ C := by
  intro f
  apply le_of_tendsto (hlim f)
  filter_upwards [hcompare f, hrough] with R hl hm
  exact hl.trans hm

theorem objective_bounded_nonempty (J : A → ℝ) (l : ℝ → A → ℝ)
    (m : ℝ → ℝ) (C : ℝ) (zeroControl : A) (hzero : J zeroControl = 0)
    (hlim : ∀ f, Tendsto (fun R => l R f) atTop (𝓝 (J f)))
    (hcompare : ∀ f, ∀ᶠ R in atTop, l R f ≤ m R)
    (hrough : ∀ᶠ R in atTop, m R ≤ C) :
    BddAbove (Set.range J) ∧ (Set.range J).Nonempty ∧
      0 ≤ objectiveSup J ∧ objectiveSup J ≤ C := by
  have hJ := objective_le_of_rates J l m C hlim hcompare hrough
  have hb : BddAbove (Set.range J) := ⟨C, by rintro _ ⟨f, rfl⟩; exact hJ f⟩
  have hn : (Set.range J).Nonempty := ⟨J zeroControl, zeroControl, rfl⟩
  refine ⟨hb, hn, ?_, ?_⟩
  · rw [← hzero]
    exact le_csSup hb (mem_range_self zeroControl)
  · exact csSup_le hn (by rintro _ ⟨f, rfl⟩; exact hJ f)

theorem uniform_real_p_threshold (J : A → ℝ) (l : ℝ → A → ℝ)
    (a : ℝ → ℝ → ℝ) (b : ℝ → ℝ)
    (hne : (Set.range J).Nonempty) (hbdd : BddAbove (Set.range J))
    (hlim : ∀ f, Tendsto (fun R => l R f) atTop (𝓝 (J f)))
    (hupperlim : Tendsto b atTop (𝓝 (objectiveSup J)))
    (hupper : ∀ᶠ R in atTop, ∀ p : ℝ, 2 ≤ p → a R p ≤ b R)
    (hlower : ∀ f, ∀ᶠ R in atTop, ∀ p : ℝ, 2 ≤ p → l R f ≤ a R p) :
    ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, 0 < R₀ ∧
      ∀ R : ℝ, R₀ ≤ R → ∀ p : ℝ, 2 ≤ p → |a R p - objectiveSup J| < ε := by
  intro ε hε
  have hnear : objectiveSup J - ε / 2 < objectiveSup J := by linarith
  obtain ⟨jf, ⟨f, rfl⟩, hf⟩ := (lt_csSup_iff hbdd hne).mp hnear
  have hlf : ∀ᶠ R in atTop, J f - ε / 2 < l R f :=
    (hlim f).eventually (eventually_gt_nhds (by linarith))
  have hbf : ∀ᶠ R in atTop, b R < objectiveSup J + ε :=
    hupperlim.eventually (eventually_lt_nhds (by linarith))
  have hall : ∀ᶠ R in atTop, ∀ p : ℝ, 2 ≤ p → |a R p - objectiveSup J| < ε := by
    filter_upwards [hupper, hlower f, hlf, hbf] with R hu hl hlfR hbfR
    intro p hp
    have hlo := hl p hp
    have hup := hu p hp
    rw [abs_lt]
    constructor <;> linarith
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp hall
  refine ⟨max R₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro R hR p hp
  exact hR₀ R ((le_max_left _ _).trans hR) p hp

theorem rough_to_uniform_real_p (J : A → ℝ) (l : ℝ → A → ℝ)
    (a : ℝ → ℝ → ℝ) (b : ℝ → ℝ) (C : ℝ)
    (zeroControl : A) (hzero : J zeroControl = 0)
    (hlim : ∀ f, Tendsto (fun R => l R f) atTop (𝓝 (J f)))
    (hrough : ∀ᶠ R in atTop, a R 2 ≤ C)
    (hupperlim : Tendsto b atTop (𝓝 (objectiveSup J)))
    (hupper : ∀ᶠ R in atTop, ∀ p : ℝ, 2 ≤ p → a R p ≤ b R)
    (hlower : ∀ f, ∀ᶠ R in atTop, ∀ p : ℝ, 2 ≤ p → l R f ≤ a R p) :
    BddAbove (Set.range J) ∧ (0 ≤ objectiveSup J ∧ objectiveSup J ≤ C) ∧
      ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, 0 < R₀ ∧
        ∀ R : ℝ, R₀ ≤ R → ∀ p : ℝ, 2 ≤ p → |a R p - objectiveSup J| < ε := by
  have hc : ∀ f, ∀ᶠ R in atTop, l R f ≤ a R 2 := by
    intro f
    filter_upwards [hlower f] with R hR
    exact hR 2 le_rfl
  obtain ⟨hb, hn, hzeroD, hDC⟩ :=
    objective_bounded_nonempty J l (fun R => a R 2) C zeroControl hzero hlim hc hrough
  exact ⟨hb, ⟨hzeroD, hDC⟩,
    uniform_real_p_threshold J l a b hn hb hlim hupperlim hupper hlower⟩

end SWER6Limits
