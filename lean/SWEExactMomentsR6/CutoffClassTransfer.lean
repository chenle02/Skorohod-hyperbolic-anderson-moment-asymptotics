module
public import SWEExactMomentsR6.CutoffTransfer
import Mathlib.Tactic
set_option autoImplicit false
@[expose] public section
open Set Filter Topology
namespace SWER6CutoffTransfer
open SWER6Limits
variable {A : Type*} {B : ℝ → Type*}

theorem two_class_cutoff_to_uniform (J : A → ℝ) (K : (N : ℝ) → B N → ℝ)
    (l : ℝ → A → ℝ) (a : ℝ → ℝ → ℝ) (m : ℝ → ℝ)
    (c : ℝ → ℝ → ℝ) (e : ℝ → ℝ) (C : ℝ)
    (zeroControl : A) (hzero : J zeroControl = 0) (zeroCut : ∀ N, B N)
    (hlim : ∀ f, Tendsto (fun R => l R f) atTop (𝓝 (J f)))
    (hrough : ∀ᶠ R in atTop, m R ≤ C)
    (happrox : ∀ N (g : B N) ε, 0 < ε → ∃ f : A, K N g - ε < J f)
    (herror : Tendsto e atTop (𝓝 0))
    (hcut : ∀ N : ℝ, 1 < N → ∀ η : ℝ, 0 < η →
      ∀ᶠ R in atTop, c N R ≤ cutoffSup K N + η)
    (htransfer : ∀ N : ℝ, 1 < N → ∀ R : ℝ, 0 < R → m R ≤ c N R + e N)
    (hupper : ∀ᶠ R in atTop, ∀ p : ℝ, 2 ≤ p → a R p ≤ m R)
    (hlower : ∀ f, ∀ᶠ R in atTop, ∀ p : ℝ, 2 ≤ p → l R f ≤ a R p) :
    BddAbove (Set.range J) ∧ (0 ≤ objectiveSup J ∧ objectiveSup J ≤ C) ∧
      Tendsto m atTop (𝓝 (objectiveSup J)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, 0 < R₀ ∧
        ∀ R : ℝ, R₀ ≤ R → ∀ p : ℝ, 2 ≤ p → |a R p - objectiveSup J| < ε := by
  have hc : ∀ f, ∀ᶠ R in atTop, l R f ≤ m R := by
    intro f
    filter_upwards [hupper, hlower f] with R hup hlo
    exact (hlo 2 le_rfl).trans (hup 2 le_rfl)
  have hb := (objective_bounded_nonempty J l m C zeroControl hzero hlim hc hrough).1
  have hd : ∀ N : ℝ, 1 < N → cutoffSup K N ≤ objectiveSup J := by
    intro N _
    exact cutoff_sup_le_global J K hb zeroCut happrox N
  exact cutoff_to_uniform_real_p J l a m c (cutoffSup K) e C zeroControl hzero
    hlim hrough herror hd hcut htransfer hupper hlower
end SWER6CutoffTransfer
