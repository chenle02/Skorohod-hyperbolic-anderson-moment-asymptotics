module
public import SWEExactMomentsR6.UniformLimits
public import SWEExactMomentsR6.CutoffExhaustion
import Mathlib.Tactic
set_option autoImplicit false
@[expose] public section
open Set Filter Topology
namespace SWER6CutoffTransfer
open SWER6Limits
variable {A : Type*}

theorem cutoff_eventual_upper (m : ℝ → ℝ) (c : ℝ → ℝ → ℝ)
    (d e : ℝ → ℝ) (D : ℝ)
    (herror : Tendsto e atTop (𝓝 0))
    (hd : ∀ N : ℝ, 1 < N → d N ≤ D)
    (hcut : ∀ N : ℝ, 1 < N → ∀ η : ℝ, 0 < η →
      ∀ᶠ R in atTop, c N R ≤ d N + η)
    (htransfer : ∀ N : ℝ, 1 < N → ∀ R : ℝ, 0 < R → m R ≤ c N R + e N) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ R in atTop, m R < D + ε := by
  intro ε hε
  have he : ∀ᶠ N in atTop, e N < ε / 2 :=
    herror.eventually (eventually_lt_nhds (by linarith))
  obtain ⟨N, hN, heN⟩ := ((eventually_gt_atTop (1 : ℝ)).and he).exists
  have hcutN := hcut N hN (ε / 2) (by linarith)
  have hdN := hd N hN
  filter_upwards [hcutN, eventually_gt_atTop (0 : ℝ)] with R hcR hR
  have ht := htransfer N hN R hR
  linarith

theorem cutoff_to_second_moment (J : A → ℝ) (l : ℝ → A → ℝ)
    (m : ℝ → ℝ) (c : ℝ → ℝ → ℝ) (d e : ℝ → ℝ) (C : ℝ)
    (zeroControl : A) (hzero : J zeroControl = 0)
    (hlim : ∀ f, Tendsto (fun R => l R f) atTop (𝓝 (J f)))
    (hcompare : ∀ f, ∀ᶠ R in atTop, l R f ≤ m R)
    (hrough : ∀ᶠ R in atTop, m R ≤ C)
    (herror : Tendsto e atTop (𝓝 0))
    (hd : ∀ N : ℝ, 1 < N → d N ≤ objectiveSup J)
    (hcut : ∀ N : ℝ, 1 < N → ∀ η : ℝ, 0 < η →
      ∀ᶠ R in atTop, c N R ≤ d N + η)
    (htransfer : ∀ N : ℝ, 1 < N → ∀ R : ℝ, 0 < R → m R ≤ c N R + e N) :
    BddAbove (Set.range J) ∧ (0 ≤ objectiveSup J ∧ objectiveSup J ≤ C) ∧
      Tendsto m atTop (𝓝 (objectiveSup J)) := by
  obtain ⟨hb, hn, h0, hC⟩ :=
    objective_bounded_nonempty J l m C zeroControl hzero hlim hcompare hrough
  refine ⟨hb, ⟨h0, hC⟩, ?_⟩
  have hu := cutoff_eventual_upper m c d e (objectiveSup J) herror hd hcut htransfer
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hnear : objectiveSup J - ε / 2 < objectiveSup J := by linarith
  obtain ⟨jf, ⟨f, rfl⟩, hf⟩ := (lt_csSup_iff hb hn).mp hnear
  have hlf : ∀ᶠ R in atTop, J f - ε / 2 < l R f :=
    (hlim f).eventually (eventually_gt_nhds (by linarith))
  filter_upwards [hu ε hε, hcompare f, hlf] with R hup hlo hlfR
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

theorem cutoff_to_uniform_real_p (J : A → ℝ) (l : ℝ → A → ℝ)
    (a : ℝ → ℝ → ℝ) (m : ℝ → ℝ) (c : ℝ → ℝ → ℝ) (d e : ℝ → ℝ) (C : ℝ)
    (zeroControl : A) (hzero : J zeroControl = 0)
    (hlim : ∀ f, Tendsto (fun R => l R f) atTop (𝓝 (J f)))
    (hrough : ∀ᶠ R in atTop, m R ≤ C)
    (herror : Tendsto e atTop (𝓝 0))
    (hd : ∀ N : ℝ, 1 < N → d N ≤ objectiveSup J)
    (hcut : ∀ N : ℝ, 1 < N → ∀ η : ℝ, 0 < η →
      ∀ᶠ R in atTop, c N R ≤ d N + η)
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
  obtain ⟨hb, hbounds, hmlim⟩ := cutoff_to_second_moment J l m c d e C
    zeroControl hzero hlim hc hrough herror hd hcut htransfer
  have hn : (Set.range J).Nonempty := ⟨J zeroControl, zeroControl, rfl⟩
  exact ⟨hb, hbounds, hmlim,
    uniform_real_p_threshold J l a m hn hb hlim hmlim hupper hlower⟩

end SWER6CutoffTransfer
