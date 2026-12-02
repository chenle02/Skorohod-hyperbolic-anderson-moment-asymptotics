module

public import SWEExactMomentsR6.DeterministicWaveSpatialDerivatives
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic

/-!
Unqualified numbered references are to the deterministic wave note, arXiv:2611.38873v1.
-/

@[expose] public section
set_option autoImplicit false

open MeasureTheory Set Filter SWER6Amplitude
open scoped Topology BigOperators

namespace SWEColored

private theorem measurable_spatialDeriv {H : ℝ → ℝ → ℝ}
    (hH : Measurable (fun q : ℝ × ℝ => H q.1 q.2))
    (hD : ∀ s, Differentiable ℝ (H s)) :
    Measurable (fun q : ℝ × ℝ => deriv (H q.1) q.2) := by
  let F (u : ℝ) (q : ℝ × ℝ) := u⁻¹ * (H q.1 (q.2+u) - H q.1 q.2)
  refine measurable_of_tendsto_metrizable' (𝓝[≠] (0 : ℝ)) (f := F) ?_
    (tendsto_pi_nhds.mpr ?_)
  · intro u
    exact measurable_const.mul ((hH.comp (by fun_prop :
      Measurable (fun q : ℝ × ℝ => (q.1,q.2+u)))).sub hH)
  · intro q
    simpa only [F, smul_eq_mul, add_comm q.2] using
      ((hD q.1 q.2).hasDerivAt.tendsto_slope_zero)

private noncomputable def waveFreePair (R : ℝ) (q : ℝ × ℝ) : ℝ :=
  (waveCutoffProfile R (q.2+R*q.1) + waveCutoffProfile R (q.2-R*q.1))/2

private theorem continuous_waveFreePair (R : ℝ) : Continuous (waveFreePair R) := by
  have hχ := (waveCutoffProfile_smooth R).continuous
  have hp : Continuous (fun q : ℝ × ℝ => waveCutoffProfile R (q.2+R*q.1)) :=
    hχ.comp (by fun_prop)
  have hn : Continuous (fun q : ℝ × ℝ => waveCutoffProfile R (q.2-R*q.1)) :=
    hχ.comp (by fun_prop)
  unfold waveFreePair
  exact (hp.add hn).div_const 2

private theorem frozenWaveAmbient_pair_eq {m : ℕ} (hm : 0 < m) (w : ℝ → ℝ)
    (V : UnitTime → ℝ → ℝ) (R : ℝ) :
    (fun q : ℝ × ℝ => frozenWaveAmbient m hm w V R q.1 q.2) =
      fun q => waveFreePair R q + R/2 * waveConeIntegral R (frozenWaveSource m hm w V R) q.1 q.2 :=
  funext fun _ => rfl

theorem continuous_frozenWaveAmbient {m : ℕ} (hm : 0 < m) {R C : ℝ}
    {w : ℝ → ℝ} {V : UnitTime → ℝ → ℝ}
    (hH : Measurable (fun q : ℝ × ℝ => frozenWaveSource m hm w V R q.1 q.2))
    (hC : ∀ s y, ‖frozenWaveSource m hm w V R s y‖ ≤ C) :
    Continuous (fun q : ℝ × ℝ => frozenWaveAmbient m hm w V R q.1 q.2) := by
  rw [frozenWaveAmbient_pair_eq]
  let K (q : ℝ × ℝ) := waveConeIntegral R (frozenWaveSource m hm w V R) q.1 q.2
  change Continuous (fun q : ℝ × ℝ => waveFreePair R q + (R/2)*K q)
  have hC0 := (norm_nonneg (frozenWaveSource m hm w V R 0 0)).trans (hC 0 0)
  have hK : Continuous K := continuous_waveConeIntegral hC0 hH hC R
  have hScaled : Continuous (fun q : ℝ × ℝ => (R/2)*K q) :=
    continuous_const.mul hK
  exact (continuous_waveFreePair R).add hScaled

private theorem bounded_finite_family_on_box {m : ℕ} (L : ℝ)
    {G : Fin m → ℝ × ℝ → ℝ} (hG : ∀ i, Continuous (G i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i t x, t ∈ Icc (0 : ℝ) 1 → x ∈ Icc (-L) L →
      ‖G i (t,x)‖ ≤ C := by
  let K := Icc (0 : ℝ) 1 ×ˢ Icc (-L) L
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hb (i : Fin m) : ∃ C : ℝ, ∀ q ∈ K, ‖G i q‖ ≤ C :=
    hK.exists_bound_of_continuousOn (hG i).continuousOn
  choose C hC using hb
  refine ⟨∑ i, |C i|, by positivity, ?_⟩
  intro i t x ht hx
  exact (hC i (t,x) ⟨ht,hx⟩).trans ((le_abs_self (C i)).trans
    (Finset.single_le_sum (fun j _ => abs_nonneg (C j)) (Finset.mem_univ i)))

private theorem bounded_spatial_product_derivatives {m : ℕ} (L : ℝ)
    {W : Fin m → ℝ → ℝ} {U : ℝ → ℝ → ℝ}
    (hW : ∀ i, ContDiff ℝ 1 (W i))
    (hU : ∀ s, Differentiable ℝ (U s))
    (hUc : Continuous (fun q : ℝ × ℝ => U q.1 q.2))
    (hUxc : Continuous (fun q : ℝ × ℝ => deriv (U q.1) q.2))
    (hzero : ∀ s y, s ∈ Icc (0 : ℝ) 1 → L < |y| → U s y = 0 ∧ deriv (U s) y = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i s y, s ∈ Icc (0 : ℝ) 1 → ‖deriv (W i * U s) y‖ ≤ C := by
  let G (i : Fin m) (q : ℝ × ℝ) :=
    deriv (W i) q.2 * U q.1 q.2 + W i q.2 * deriv (U q.1) q.2
  have hG (i : Fin m) : Continuous (G i) := by
    have h1 : Continuous (fun q : ℝ × ℝ => deriv (W i) q.2) :=
      (contDiff_one_iff_deriv.mp (hW i)).2.comp continuous_snd
    have h2 : Continuous (fun q : ℝ × ℝ => W i q.2) :=
      (hW i).continuous.comp continuous_snd
    exact (h1.mul hUc).add (h2.mul hUxc)
  obtain ⟨C,hC0,hC⟩ := bounded_finite_family_on_box L hG
  refine ⟨C,hC0,?_⟩
  intro i s y hs
  rw [deriv_mul ((hW i).differentiable (by simp) y) (hU s y)]
  by_cases hy : y ∈ Icc (-L) L
  · exact hC i s y hs hy
  · have hy' : L < |y| := lt_of_not_ge (fun h => hy (abs_le.mp h))
    obtain ⟨hu,hux⟩ := hzero s y hs hy'
    simpa only [hu,hux,mul_zero,add_zero,norm_zero] using hC0

private theorem frozenWaveAmbient_spatial_zero_outside {m : ℕ} (hm : 0 < m) {R B : ℝ}
    (hR : 0 < R) (hB : 0 ≤ B) {w : ℝ → ℝ} (hw : 0 ≤ w (1/(m : ℝ)))
    {V : UnitTime → ℝ → ℝ}
    (hV : Measurable (fun q : UnitTime × ℝ => V q.1 q.2))
    (hV0 : ∀ t x, 0 ≤ V t x) (hVB : ∀ t x, V t x ≤ B)
    (s y : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (hy : 2*(R+1)+R < |y|) :
    frozenWaveAmbient m hm w V R s y = 0 ∧ deriv (frozenWaveAmbient m hm w V R s) y = 0 := by
  have hy' : 2*(R+1)+R*s < |y| :=
    by
      have hprod : R*s ≤ R := mul_le_of_le_one_right hR.le hs.2
      linarith
  let t : UnitTime := ⟨s,hs⟩
  have he : frozenWaveAmbient m hm w V R s = frozenWaveSolution m hm w V R t :=
    funext fun z => frozenWaveAmbient_eq_solution hm hR hB hw hV hV0 hVB t z
  rw [he]
  unfold frozenWaveSolution
  refine ⟨freeWaveSolution_eq_zero_outside_expanded_interval hR _
    (waveCutoffProfile_zero_outside hR) t y hy', ?_⟩
  simpa only [iteratedDeriv_one] using
    iteratedDeriv_freeWaveSolution_eq_zero_outside_expanded_interval hR _
      (waveCutoffProfile_zero_outside hR) t y hy' 1

/-- On the unit time interval, the source on a frozen section is the
corresponding block potential times the actual ambient solution. -/
theorem frozenWaveSource_eq_ambient {m : ℕ} (hm : 0 < m) {R B : ℝ}
    (hR : 0 < R) (hB : 0 ≤ B) {w : ℝ → ℝ} (hw : 0 ≤ w (1/(m : ℝ)))
    {V : UnitTime → ℝ → ℝ}
    (hV : Measurable (fun q : UnitTime × ℝ => V q.1 q.2))
    (hV0 : ∀ t x, 0 ≤ V t x) (hVB : ∀ t x, V t x ≤ B)
    (t : UnitTime) :
    frozenWaveSource m hm w V R t.val =
      frozenWaveBlock m w V (waveBlockIndex m hm t) * frozenWaveAmbient m hm w V R t.val := by
  funext y
  rw [Pi.mul_apply, frozenWaveAmbient_eq_solution hm hR hB hw hV hV0 hVB]
  simp only [frozenWaveSource, extendUnitPotential, dite_eq_left t.property]
  rfl

private theorem frozenWaveSource_eq_zero_off_unit {m : ℕ} (hm : 0 < m)
    (w : ℝ → ℝ) (V : UnitTime → ℝ → ℝ) (R s : ℝ) (hs : s ∉ Icc (0 : ℝ) 1) :
    frozenWaveSource m hm w V R s = fun _ => 0 := by
  funext y
  simp only [frozenWaveSource, extendUnitPotential, dite_eq_right hs, zero_mul]

private theorem spatial_product_spec {m : ℕ} (L : ℝ)
    {W : Fin m → ℝ → ℝ} {U H : ℝ → ℝ → ℝ} {i : UnitTime → Fin m}
    (hW : ∀ j, ContDiff ℝ 1 (W j))
    (hU : ∀ s, Differentiable ℝ (U s))
    (hUc : Continuous (fun q : ℝ × ℝ => U q.1 q.2))
    (hUxc : Continuous (fun q : ℝ × ℝ => deriv (U q.1) q.2))
    (hzero : ∀ s y, s ∈ Icc (0 : ℝ) 1 → L < |y| → U s y = 0 ∧ deriv (U s) y = 0)
    (hin : ∀ t : UnitTime, H t.val = W (i t) * U t.val)
    (hout : ∀ s ∉ Icc (0 : ℝ) 1, H s = fun _ => 0)
    (hH : Measurable (fun q : ℝ × ℝ => H q.1 q.2)) :
    Measurable (fun q : ℝ × ℝ => deriv (H q.1) q.2) ∧
      (∃ C : ℝ, ∀ s y, ‖deriv (H s) y‖ ≤ C) ∧ ∀ s, ContDiff ℝ 1 (H s) := by
  have hUC1 (s : ℝ) : ContDiff ℝ 1 (U s) :=
    contDiff_one_iff_deriv.mpr ⟨hU s, hUxc.comp (continuous_const.prodMk continuous_id)⟩
  have hc (s : ℝ) : ContDiff ℝ 1 (H s) := by
    by_cases hs : s ∈ Icc (0 : ℝ) 1
    · rw [hin ⟨s,hs⟩]
      exact (hW _).mul (hUC1 s)
    · rw [hout s hs]
      exact contDiff_const
  refine ⟨measurable_spatialDeriv hH (fun s => (hc s).differentiable (by simp)), ?_, hc⟩
  obtain ⟨C,hC0,hC⟩ := bounded_spatial_product_derivatives L hW hU hUc hUxc hzero
  refine ⟨C,fun s y => ?_⟩
  by_cases hs : s ∈ Icc (0 : ℝ) 1
  · rw [hin ⟨s,hs⟩]
    exact hC _ s y hs
  · rw [hout s hs, deriv_const, norm_zero]
    exact hC0

/-- Under the note's C¹ spatial regularity, the spatial derivative of
the frozen source is jointly measurable, uniformly bounded, and
continuous in space for each integration time. -/
theorem frozenWaveSource_spatialDeriv_spec {m : ℕ} (hm : 0 < m) {R B : ℝ}
    (hR : 0 < R) (hB : 0 ≤ B) {w : ℝ → ℝ} (hw : 0 ≤ w (1/(m : ℝ)))
    {V : UnitTime → ℝ → ℝ}
    (hV : Measurable (fun q : UnitTime × ℝ => V q.1 q.2))
    (hV0 : ∀ t x, 0 ≤ V t x) (hVB : ∀ t x, V t x ≤ B)
    (hVc : ∀ t, ContDiff ℝ 1 (V t)) :
    Measurable (fun q : ℝ × ℝ => deriv (frozenWaveSource m hm w V R q.1) q.2) ∧
    (∃ C : ℝ, ∀ s y, ‖deriv (frozenWaveSource m hm w V R s) y‖ ≤ C) ∧
    ∀ s, ContDiff ℝ 1 (frozenWaveSource m hm w V R s) := by
  obtain ⟨U, hUdef⟩ : ∃ U : ℝ → ℝ → ℝ, U = frozenWaveAmbient m hm w V R := ⟨_, rfl⟩
  have hVc' (t : UnitTime) := (hVc t).continuous
  have hU (s : ℝ) : Differentiable ℝ (U s) := by
    rw [hUdef]
    intro y
    exact (frozenWaveAmbient_firstDerivatives hm hR hB hw hV hV0 hVB hVc' s y).1.differentiableAt
  have hUxc : Continuous (fun q : ℝ × ℝ => deriv (U q.1) q.2) := by
    rw [hUdef]
    exact (frozenWaveAmbient_continuous_firstPartials hm hR hB hw hV hV0 hVB hVc').1
  obtain ⟨hH, hbound, _⟩ := frozenWaveSource_spec hm hR hB hw hV hV0 hVB hVc'
  have hUc : Continuous (fun q : ℝ × ℝ => U q.1 q.2) := by
    rw [hUdef]
    exact continuous_frozenWaveAmbient (R := R) (w := w) (V := V) hm hH hbound
  have hzero (s y : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (hy : 2*(R+1)+R < |y|) :
      U s y = 0 ∧ deriv (U s) y = 0 := by
    rw [hUdef]
    exact frozenWaveAmbient_spatial_zero_outside hm hR hB hw hV hV0 hVB s y hs hy
  have hEq (t : UnitTime) : frozenWaveSource m hm w V R t.val =
      frozenWaveBlock m w V (waveBlockIndex m hm t) * U t.val := by
    rw [hUdef]
    exact frozenWaveSource_eq_ambient hm hR hB hw hV hV0 hVB t
  exact spatial_product_spec (2*(R+1)+R) (frozenWaveBlock_contDiff_one w hVc)
    hU hUc hUxc hzero hEq (frozenWaveSource_eq_zero_off_unit hm w V R) hH

/-- The spatial second derivative in (3.4) for the frozen solution on
the closed unit time interval. -/
theorem frozenWaveSolution_secondSpatialDerivative {m : ℕ} (hm : 0 < m) {R B : ℝ}
    (hR : 0 < R) (hB : 0 ≤ B) {w : ℝ → ℝ} (hw : 0 ≤ w (1/(m : ℝ)))
    {V : UnitTime → ℝ → ℝ}
    (hV : Measurable (fun q : UnitTime × ℝ => V q.1 q.2))
    (hV0 : ∀ t x, 0 ≤ V t x) (hVB : ∀ t x, V t x ≤ B)
    (hVc : ∀ t, ContDiff ℝ 1 (V t)) (t : UnitTime) (x : ℝ) :
    let Hx := fun s => deriv (frozenWaveSource m hm w V R s)
    let χ'' := deriv (deriv (waveCutoffProfile R))
    HasDerivAt (deriv (frozenWaveSolution m hm w V R t))
      ((χ'' (x+R*t.val)+χ'' (x-R*t.val))/2 +
        R/2*(waveConeEdge R Hx t.val x - waveConeEdge (-R) Hx t.val x)) x := by
  dsimp only
  obtain ⟨H,hHeq⟩ : ∃ H : ℝ → ℝ → ℝ, H = frozenWaveSource m hm w V R := ⟨_,rfl⟩
  let τ : ℝ := t.val
  have hVc' (s : UnitTime) := (hVc s).continuous
  have hspec := frozenWaveSource_spec hm hR hB hw hV hV0 hVB hVc'
  have hspecx := frozenWaveSource_spatialDeriv_spec hm hR hB hw hV hV0 hVB hVc
  rw [← hHeq] at hspec hspecx
  obtain ⟨hM,hN,_⟩ := hspec
  obtain ⟨hMx,⟨C,hNx⟩,hCx⟩ := hspecx
  have hHD (s y : ℝ) : HasDerivAt (H s) (deriv (H s) y) y :=
    ((hCx s).differentiable (by simp) y).hasDerivAt
  have hp := hasDerivAt_waveConeEdge_space hM hN hMx hNx hHD R τ x
  have hn := hasDerivAt_waveConeEdge_space hM hN hMx hNx hHD (-R) τ x
  let χ' := deriv (waveCutoffProfile R)
  have hχ' : Differentiable ℝ χ' :=
    (ContDiff.deriv' (n := 1) ((waveCutoffProfile_smooth R).of_le (by simp))).differentiable (by simp)
  have hxp := (hχ' (x+R*τ)).hasDerivAt.comp x ((hasDerivAt_id x).add_const (R*τ))
  have hxm := (hχ' (x-R*τ)).hasDerivAt.comp x ((hasDerivAt_id x).sub_const (R*τ))
  have he : deriv (frozenWaveSolution m hm w V R t) =
      fun y => (χ' (y+R*τ)+χ' (y-R*τ))/2 +
        R/2*(waveConeEdge R H τ y - waveConeEdge (-R) H τ y) := by
    funext y
    rw [hHeq]
    exact (frozenWaveSolution_firstDerivatives hm hR hB hw hV hV0 hVB hVc' t y).1.deriv
  rw [he, ← hHeq]
  simpa only [Function.comp_def,id_eq,mul_one] using
    ((hxp.fun_add hxm).div_const 2).fun_add ((hp.fun_sub hn).const_mul (R/2))

/-- The second spatial derivative of the frozen solution is continuous
jointly on the closed unit time interval, including the slab interfaces. -/
theorem continuous_frozenWaveSolution_secondSpatialDerivative {m : ℕ} (hm : 0 < m) {R B : ℝ}
    (hR : 0 < R) (hB : 0 ≤ B) {w : ℝ → ℝ} (hw : 0 ≤ w (1/(m : ℝ)))
    {V : UnitTime → ℝ → ℝ}
    (hV : Measurable (fun q : UnitTime × ℝ => V q.1 q.2))
    (hV0 : ∀ t x, 0 ≤ V t x) (hVB : ∀ t x, V t x ≤ B)
    (hVc : ∀ t, ContDiff ℝ 1 (V t)) :
    Continuous (fun q : UnitTime × ℝ => deriv (deriv (frozenWaveSolution m hm w V R q.1)) q.2) := by
  let Hx (s : ℝ) := deriv (frozenWaveSource m hm w V R s)
  let χ'' := deriv (deriv (waveCutoffProfile R))
  obtain ⟨hM,⟨C,hN⟩,hS⟩ := frozenWaveSource_spatialDeriv_spec hm hR hB hw hV hV0 hVB hVc
  have hS' (s : ℝ) : Continuous (Hx s) := (contDiff_one_iff_deriv.mp (hS s)).2
  have hχ'' : Continuous χ'' := by
    have hχ : ContDiff ℝ (1+1) (waveCutoffProfile R) :=
      (waveCutoffProfile_smooth R).of_le (by simp)
    exact (contDiff_one_iff_deriv.mp (ContDiff.deriv' hχ)).2
  let inc (q : UnitTime × ℝ) : ℝ × ℝ := (q.1.val,q.2)
  have hinc : Continuous inc := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  let ep (q : UnitTime × ℝ) := waveConeEdge R Hx q.1.val q.2
  let em (q : UnitTime × ℝ) := waveConeEdge (-R) Hx q.1.val q.2
  have hp : Continuous ep := (continuous_waveConeEdge hM hN hS' R).comp hinc
  have hn : Continuous em := (continuous_waveConeEdge hM hN hS' (-R)).comp hinc
  have hRt : Continuous (fun q : UnitTime × ℝ => R*q.1.val) :=
    continuous_const.mul (continuous_subtype_val.comp continuous_fst)
  have hplus : Continuous (fun q : UnitTime × ℝ => χ'' (q.2+R*q.1.val)) :=
    hχ''.comp (continuous_snd.add hRt)
  have hminus : Continuous (fun q : UnitTime × ℝ => χ'' (q.2-R*q.1.val)) :=
    hχ''.comp (continuous_snd.sub hRt)
  have he : (fun q : UnitTime × ℝ => deriv (deriv (frozenWaveSolution m hm w V R q.1)) q.2) =
      fun q => (χ'' (q.2+R*q.1.val)+χ'' (q.2-R*q.1.val))/2 + R/2*(ep q-em q) := by
    funext q
    exact (frozenWaveSolution_secondSpatialDerivative hm hR hB hw hV hV0 hVB hVc q.1 q.2).deriv
  rw [he]
  exact ((hplus.add hminus).div_const 2).add (continuous_const.mul (hp.sub hn))

end SWEColored
