module
public import SWEExactMomentsR6.UniformLimits
import Mathlib.Tactic
set_option autoImplicit false
@[expose] public section
open Set Filter Topology
namespace SWER6Limits
variable {A : Type*} {B : ℝ → Type*}
noncomputable def cutoffSup (K : (N : ℝ) → B N → ℝ) (N : ℝ) : ℝ :=
  sSup (Set.range (K N))

theorem cutoff_control_le_global (J : A → ℝ) (K : (N : ℝ) → B N → ℝ)
    (hbdd : BddAbove (Set.range J))
    (happrox : ∀ N (g : B N) ε, 0 < ε → ∃ f : A, K N g - ε < J f) :
    ∀ N (g : B N), K N g ≤ objectiveSup J := by
  intro N g
  by_contra h
  have hlt : objectiveSup J < K N g := lt_of_not_ge h
  obtain ⟨f, hf⟩ := happrox N g ((K N g - objectiveSup J) / 2) (by linarith)
  have hJ : J f ≤ objectiveSup J := le_csSup hbdd (mem_range_self f)
  linarith

theorem cutoff_sup_le_global (J : A → ℝ) (K : (N : ℝ) → B N → ℝ)
    (hbdd : BddAbove (Set.range J)) (zeroCut : ∀ N, B N)
    (happrox : ∀ N (g : B N) ε, 0 < ε → ∃ f : A, K N g - ε < J f) :
    ∀ N, cutoffSup K N ≤ objectiveSup J := by
  intro N
  apply csSup_le (show (Set.range (K N)).Nonempty from ⟨K N (zeroCut N), zeroCut N, rfl⟩)
  rintro _ ⟨g, rfl⟩
  exact cutoff_control_le_global J K hbdd happrox N g

theorem cutoff_exhaustion (J : A → ℝ) (K : (N : ℝ) → B N → ℝ)
    (hne : (Set.range J).Nonempty) (hbdd : BddAbove (Set.range J))
    (zeroCut : ∀ N, B N) (hzeroCut : ∀ N, K N (zeroCut N) = 0)
    (happrox : ∀ N (g : B N) ε, 0 < ε → ∃ f : A, K N g - ε < J f)
    (hmono : ∀ N M, N ≤ M → ∀ g : B N, ∃ h : B M, K N g ≤ K M h)
    (hcofinal : ∀ f : A, ∀ᶠ N in atTop, ∃ g : B N, K N g = J f) :
    (∀ N, BddAbove (Set.range (K N)) ∧ 0 ≤ cutoffSup K N ∧
      cutoffSup K N ≤ objectiveSup J) ∧ Monotone (cutoffSup K) ∧
      Tendsto (cutoffSup K) atTop (𝓝 (objectiveSup J)) := by
  have hcontrol := cutoff_control_le_global J K hbdd happrox
  have hbounded : ∀ N, BddAbove (Set.range (K N)) := by
    intro N
    exact ⟨objectiveSup J, by rintro _ ⟨g, rfl⟩; exact hcontrol N g⟩
  have hnonempty : ∀ N, (Set.range (K N)).Nonempty :=
    fun N => ⟨K N (zeroCut N), zeroCut N, rfl⟩
  have hle := cutoff_sup_le_global J K hbdd zeroCut happrox
  have hm : Monotone (cutoffSup K) := by
    intro N M hNM
    apply csSup_le (hnonempty N)
    rintro _ ⟨g, rfl⟩
    obtain ⟨h, hh⟩ := hmono N M hNM g
    exact hh.trans (le_csSup (hbounded M) (mem_range_self h))
  refine ⟨?_, hm, tendsto_atTop_isLUB hm ?_⟩
  · intro N
    refine ⟨hbounded N, ?_, hle N⟩
    rw [← hzeroCut N]
    exact le_csSup (hbounded N) (mem_range_self (zeroCut N))
  · constructor
    · rintro _ ⟨N, rfl⟩
      exact hle N
    · intro c hc
      apply csSup_le hne
      rintro _ ⟨f, rfl⟩
      obtain ⟨N, g, hg⟩ := (hcofinal f).exists
      have hK : K N g ≤ cutoffSup K N := le_csSup (hbounded N) (mem_range_self g)
      have hNc : cutoffSup K N ≤ c := hc (mem_range_self N)
      rw [← hg]
      exact hK.trans hNc
end SWER6Limits
