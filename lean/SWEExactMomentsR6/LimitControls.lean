module
public import SWEExactMomentsR6.UniformLimits
public import SWEExactMomentsR6.CutoffExhaustion
public import SWEExactMomentsR6.PhysicalThreshold
import Mathlib.Tactic
set_option autoImplicit false
@[expose] public section
open Set Filter Topology
namespace SWER6LimitControls
open SWER6Limits
abbrev BelowOne := {x : ℝ // x < 1}
def nearObjective (f : BelowOne) : ℝ := f.val

theorem nearObjective_bdd : BddAbove (Set.range nearObjective) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨f, rfl⟩
  exact f.property.le

theorem nearObjective_sup : objectiveSup nearObjective = 1 := by
  have he : Set.range nearObjective = Set.Iio (1 : ℝ) := by
    ext x
    simp only [mem_range, mem_Iio]
    constructor
    · rintro ⟨f, rfl⟩
      exact f.property
    · intro hx
      exact ⟨⟨x, hx⟩, rfl⟩
  rw [objectiveSup, he, csSup_Iio]

theorem nearObjective_not_attained : ¬ ∃ f : BelowOne, nearObjective f = objectiveSup nearObjective := by
  rintro ⟨f, hf⟩
  rw [nearObjective_sup] at hf
  exact (ne_of_lt f.property) hf

theorem nonattained_objective_uniform_consumer :
    ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, 0 < R₀ ∧
      ∀ R : ℝ, R₀ ≤ R → ∀ p : ℝ, 2 ≤ p → |(1 : ℝ) - objectiveSup nearObjective| < ε := by
  have hn : (Set.range nearObjective).Nonempty := ⟨0, ⟨0, by norm_num⟩, rfl⟩
  apply uniform_real_p_threshold nearObjective (fun _ f => nearObjective f)
    (fun _ _ => 1) (fun _ => 1) hn nearObjective_bdd
  · intro f
    exact tendsto_const_nhds
  · rw [nearObjective_sup]
    exact tendsto_const_nhds
  · exact Eventually.of_forall (fun _ _ _ => le_rfl)
  · intro f
    exact Eventually.of_forall (fun _ _ _ => f.property.le)

theorem nearObjective_nonconstant : ∃ f g : BelowOne, nearObjective f ≠ nearObjective g := by
  refine ⟨⟨0, by norm_num⟩, ⟨1 / 2, by norm_num⟩, ?_⟩
  norm_num [nearObjective]

def optionalObjective (_ : ℝ) (g : Option BelowOne) : ℝ := g.elim 0 nearObjective

theorem distinct_class_exhaustion_consumer :
    Tendsto (cutoffSup optionalObjective) atTop (𝓝 (objectiveSup nearObjective)) := by
  have hn : (Set.range nearObjective).Nonempty := ⟨0, ⟨0, by norm_num⟩, rfl⟩
  apply (cutoff_exhaustion nearObjective optionalObjective hn nearObjective_bdd
    (fun _ => none) (fun _ => rfl) ?_ ?_ ?_).2.2
  · intro N g ε hε
    cases g with
    | none =>
      refine ⟨⟨0, by norm_num⟩, ?_⟩
      dsimp [optionalObjective, nearObjective]
      linarith
    | some g =>
      refine ⟨g, ?_⟩
      dsimp [optionalObjective]
      linarith
  · exact fun _ _ _ g => ⟨g, le_rfl⟩
  · exact fun f => Eventually.of_forall (fun _ => ⟨some f, rfl⟩)

noncomputable def pointwiseOnly (R p : ℝ) : ℝ := if R < p then 1 else 0

theorem pointwiseOnly_fixed_p (p : ℝ) :
    Tendsto (fun R => pointwiseOnly R p) atTop (𝓝 0) := by
  have he : (fun R => pointwiseOnly R p) =ᶠ[atTop] (fun _ => (0 : ℝ)) := by
    filter_upwards [eventually_ge_atTop p] with R hR
    simp [pointwiseOnly, not_lt.mpr hR]
  exact tendsto_const_nhds.congr' he.symm

theorem pointwiseOnly_not_uniform :
    ¬ ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R → ∀ p : ℝ, 2 ≤ p → |pointwiseOnly R p| < 1 / 2 := by
  rintro ⟨R₀, h⟩
  let R := max R₀ 2
  have hR : R₀ ≤ R := le_max_left _ _
  have hp : 2 ≤ R + 1 := by dsimp [R]; linarith [le_max_right R₀ (2 : ℝ)]
  have hh := h R hR (R + 1) hp
  have hlt : R < R + 1 := by linarith
  norm_num [pointwiseOnly, hlt] at hh

theorem unbounded_objective : ¬ BddAbove (Set.range (fun x : ℝ => x)) := by
  simp [not_bddAbove_univ]

theorem no_unbounded_sup_domination : ¬ ∀ x : ℝ, x ≤ objectiveSup (fun y : ℝ => y) := by
  intro h
  have hbad := h (objectiveSup (fun y : ℝ => y) + 1)
  linarith

def globalBinary (f : Bool) : ℝ := if f then 1 else 0
def cutoffZero (_ : ℝ) (_ : Unit) : ℝ := 0

theorem binary_sup : objectiveSup globalBinary = 1 := by
  apply le_antisymm
  · apply csSup_le (show (Set.range globalBinary).Nonempty from ⟨0, false, rfl⟩)
    rintro _ ⟨f, rfl⟩
    cases f <;> norm_num [globalBinary]
  · apply le_csSup (show BddAbove (Set.range globalBinary) from ?_) (show 1 ∈ Set.range globalBinary from ⟨true, rfl⟩)
    exact ⟨1, by rintro _ ⟨f, rfl⟩; cases f <;> norm_num [globalBinary]⟩

theorem zero_cutoff_sup (N : ℝ) : cutoffSup cutoffZero N = 0 := by
  change sSup (Set.range (fun _ : Unit => (0 : ℝ))) = 0
  simp

theorem missing_cofinal_bridges :
    (∀ N (g : Unit) ε, 0 < ε → ∃ f : Bool, cutoffZero N g - ε < globalBinary f) ∧
    (∀ N M : ℝ, N ≤ M → ∀ g : Unit, ∃ h : Unit, cutoffZero N g ≤ cutoffZero M h) ∧
    (¬ ∀ f : Bool, ∀ᶠ N in atTop, ∃ g : Unit, cutoffZero N g = globalBinary f) := by
  refine ⟨?_, ?_, ?_⟩
  · intro N g ε hε
    exact ⟨false, by simpa [cutoffZero, globalBinary] using neg_neg_of_pos hε⟩
  · exact fun _ _ _ _ => ⟨(), le_rfl⟩
  · intro h
    obtain ⟨N, g, hg⟩ := (h true).exists
    norm_num [cutoffZero, globalBinary] at hg

theorem missing_cofinal_limit_fails :
    ¬ Tendsto (cutoffSup cutoffZero) atTop (𝓝 (objectiveSup globalBinary)) := by
  intro h
  have h0 : Tendsto (cutoffSup cutoffZero) atTop (𝓝 0) := by
    have he : cutoffSup cutoffZero = (fun _ : ℝ => (0 : ℝ)) := funext zero_cutoff_sup
    rw [he]
    exact tendsto_const_nhds
  have he := tendsto_nhds_unique h h0
  norm_num [binary_sup] at he

theorem shrinking_time_joint_scale (n : ℝ) (hn : 1 ≤ n) :
    0 < 1 / n ∧ 2 ≤ n ^ 4 + 2 ∧
    (n ^ 4 + 2 - 1) * (1 / n) ^ (3 : ℝ) = n + 1 / n ^ 3 ∧
    n ≤ (n ^ 4 + 2 - 1) * (1 / n) ^ (3 : ℝ) := by
  have hn0 : 0 < n := by linarith
  have he : (n ^ 4 + 2 - 1) * (1 / n) ^ (3 : ℝ) = n + 1 / n ^ 3 := by
    norm_cast
    field_simp
    <;> ring
  refine ⟨by positivity, by nlinarith [pow_nonneg hn0.le 4], he, ?_⟩
  rw [he]
  exact le_add_of_nonneg_right (by positivity)
end SWER6LimitControls
