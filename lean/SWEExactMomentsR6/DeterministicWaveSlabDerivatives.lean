module

public import SWEExactMomentsR6.DeterministicWaveSourceDerivative
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
Unqualified numbered references are to the deterministic wave note, arXiv:2611.38873v1.
-/

@[expose] public section
set_option autoImplicit false

open MeasureTheory Set Filter SWER6Amplitude
open scoped Topology

namespace SWEColored

private noncomputable def partialLinearMap (a b : ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  ((ContinuousLinearMap.id ℝ ℝ).smulRight a).coprod
    ((ContinuousLinearMap.id ℝ ℝ).smulRight b)

private theorem partialLinearMap_apply (a b : ℝ) (v : ℝ × ℝ) :
    partialLinearMap a b v = a*v.1+b*v.2 := by
  simp [partialLinearMap, smul_eq_mul, mul_comm]

private theorem hasFDerivAt_of_continuousPartials
    {f A B : ℝ → ℝ → ℝ} {q : ℝ × ℝ}
    (ht : ∀ᶠ p : ℝ × ℝ in 𝓝 q, HasDerivAt (fun t => f t p.2) (A p.1 p.2) p.1)
    (hx : ∀ᶠ p : ℝ × ℝ in 𝓝 q, HasDerivAt (f p.1) (B p.1 p.2) p.2)
    (hA : ContinuousAt (fun p : ℝ × ℝ => A p.1 p.2) q)
    (hB : ContinuousAt (fun p : ℝ × ℝ => B p.1 p.2) q) :
    HasFDerivAt (fun p : ℝ × ℝ => f p.1 p.2)
      (partialLinearMap (A q.1 q.2) (B q.1 q.2)) q := by
  let L := ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)
  have hAL := L.continuous.continuousAt.comp hA
  have hBL := L.continuous.continuousAt.comp hB
  exact (hasStrictFDerivAt_uncurry_coprod
    (f := f) (f₁ := fun t x => L (A t x)) (f₂ := fun t x => L (B t x))
    (ht.mono fun _ hp => hp.hasFDerivAt)
    (hx.mono fun _ hp => hp.hasFDerivAt) hAL hBL).hasFDerivAt

private noncomputable def waveCharacteristicPrimitive (c : ℝ) (H : ℝ → ℝ → ℝ)
    (t z : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, H s (z-c*s)

private theorem waveCharacteristicPrimitive_eq_edge (c : ℝ) (H : ℝ → ℝ → ℝ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (z : ℝ) :
    waveCharacteristicPrimitive c H t z = waveConeEdge c H t (z-c*t) := by
  rw [waveConeEdge_eq_intervalIntegral c H ht]
  unfold waveCharacteristicPrimitive
  congr 1
  funext s
  rw [show z-c*t+c*(t-s)=z-c*s by ring]

private theorem hasDerivAt_characteristic_time {H : ℝ → ℝ → ℝ} {B : ℝ}
    (hH : Measurable (fun p : ℝ × ℝ => H p.1 p.2))
    (hB : ∀ s y, ‖H s y‖ ≤ B) (c t z : ℝ)
    (hc : ContinuousAt (fun s => H s (z-c*s)) t) :
    HasDerivAt (fun u => waveCharacteristicPrimitive c H u z) (H t (z-c*t)) t := by
  have hm : Measurable (fun s => H s (z-c*s)) :=
    hH.comp (by fun_prop : Measurable (fun s : ℝ => (s,z-c*s)))
  have hi (a b : ℝ) : IntegrableOn (fun s => H s (z-c*s)) (Ioc a b) :=
    (integrableOn_const (C := B) (hs := measure_Ioc_lt_top.ne)).mono'
      hm.aestronglyMeasurable (Eventually.of_forall fun s => hB s _)
  exact intervalIntegral.integral_hasDerivAt_right ⟨hi 0 t, hi t 0⟩
    hm.aestronglyMeasurable.stronglyMeasurableAtFilter hc

private theorem hasDerivAt_characteristic_space {H Hx : ℝ → ℝ → ℝ} {B C : ℝ}
    (hH : Measurable (fun p : ℝ × ℝ => H p.1 p.2)) (hB : ∀ s y, ‖H s y‖ ≤ B)
    (hHx : Measurable (fun p : ℝ × ℝ => Hx p.1 p.2)) (hC : ∀ s y, ‖Hx s y‖ ≤ C)
    (hD : ∀ s y, HasDerivAt (H s) (Hx s y) y) (c : ℝ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (z : ℝ) :
    HasDerivAt (waveCharacteristicPrimitive c H t)
      (waveConeEdge c Hx t (z-c*t)) z := by
  rw [show waveCharacteristicPrimitive c H t =
    (fun y => waveConeEdge c H t (y-c*t)) from funext (waveCharacteristicPrimitive_eq_edge c H ht)]
  have h := hasDerivAt_waveConeEdge_space hH hB hHx hC hD c t (z-c*t)
  have hd := h.comp z ((hasDerivAt_id z).sub_const (c*t))
  simpa only [Function.comp_def, id_eq, mul_one] using hd

/-- Inside any open interval where the source is jointly continuous,
differentiating the cone edge in time gives the moving-endpoint value
and the integral of the spatial derivative along the same edge. -/
theorem hasDerivAt_waveConeEdge_time {H Hx : ℝ → ℝ → ℝ} {B C : ℝ}
    (hH : Measurable (fun p : ℝ × ℝ => H p.1 p.2)) (hB : ∀ s y, ‖H s y‖ ≤ B)
    (hHx : Measurable (fun p : ℝ × ℝ => Hx p.1 p.2)) (hC : ∀ s y, ‖Hx s y‖ ≤ C)
    (hD : ∀ s y, HasDerivAt (H s) (Hx s y) y) (hCx : ∀ s, Continuous (Hx s))
    {S : Set ℝ} (hS : IsOpen S) (hsub : S ⊆ Ioo (0 : ℝ) 1)
    (hcont : ContinuousOn (fun p : ℝ × ℝ => H p.1 p.2) (S ×ˢ univ))
    (c : ℝ) {t : ℝ} (ht : t ∈ S) (x : ℝ) :
    HasDerivAt (fun u => waveConeEdge c H u x)
      (H t x+c*waveConeEdge c Hx t x) t := by
  let z := x+c*t
  let P := waveCharacteristicPrimitive c H
  have hbox : IsOpen (S ×ˢ (univ : Set ℝ)) := hS.prod isOpen_univ
  have hqn : ∀ᶠ q : ℝ × ℝ in 𝓝 (t,z), q ∈ S ×ˢ (univ : Set ℝ) :=
    hbox.mem_nhds ⟨ht,mem_univ _⟩
  have hAlong (p : ℝ × ℝ) (hp : p ∈ S ×ˢ (univ : Set ℝ)) :
      ContinuousAt (fun s => H s (p.2-c*s)) p.1 := by
    have hf : Continuous (fun s : ℝ => (s,p.2-c*s)) := by fun_prop
    have hc := hcont.continuousAt (hbox.mem_nhds
      (show (p.1,p.2-c*p.1) ∈ S ×ˢ (univ : Set ℝ) from ⟨hp.1,mem_univ _⟩))
    exact hc.comp (f := fun s : ℝ => (s,p.2-c*s)) (x := p.1) hf.continuousAt
  have hPa : HasFDerivAt (fun p : ℝ × ℝ => P p.1 p.2)
      (partialLinearMap (H t (z-c*t)) (waveConeEdge c Hx t (z-c*t))) (t,z) := by
    refine hasFDerivAt_of_continuousPartials (f := P) (q := (t,z))
      (A := fun u v => H u (v-c*u))
      (B := fun u v => waveConeEdge c Hx u (v-c*u)) ?_ ?_ ?_ ?_
    · exact hqn.mono fun p hp => hasDerivAt_characteristic_time hH hB c p.1 p.2 (hAlong p hp)
    · exact hqn.mono fun p hp => hasDerivAt_characteristic_space hH hB hHx hC hD c
        ⟨(hsub hp.1).1.le,(hsub hp.1).2.le⟩ p.2
    · have hf : Continuous (fun p : ℝ × ℝ => (p.1,p.2-c*p.1)) := by fun_prop
      exact (hcont.continuousAt (hbox.mem_nhds (show (t,z-c*t) ∈ S ×ˢ (univ : Set ℝ) from ⟨ht,mem_univ _⟩))).comp (f := fun p : ℝ × ℝ => (p.1,p.2-c*p.1)) (x := (t,z)) hf.continuousAt
    · have hf : Continuous (fun p : ℝ × ℝ => (p.1,p.2-c*p.1)) := by fun_prop
      exact ((continuous_waveConeEdge hHx hC hCx c).comp hf).continuousAt
  have hg : HasDerivAt (fun u : ℝ => (u,x+c*u)) (1,c) t := by
    simpa only [id_eq,mul_one] using HasDerivAt.prodMk
      (hasDerivAt_id t) (((hasDerivAt_id t).const_mul c).const_add x)
  have hd := hPa.comp_hasDerivAt t hg
  have hval : z-c*t=x := by dsimp [z]; ring
  rw [partialLinearMap_apply, hval, mul_one, mul_comm (waveConeEdge c Hx t x) c] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [hS.mem_nhds ht] with u hu
  change waveConeEdge c H u x = waveCharacteristicPrimitive c H u (x+c*u)
  rw [waveCharacteristicPrimitive_eq_edge c H ⟨(hsub hu).1.le,(hsub hu).2.le⟩]
  rw [show x+c*u-c*u=x by ring]

/-- The interior of the i-th time slab in the uniform partition. -/
def waveSlabTime (m : ℕ) (i : Fin m) : Set ℝ :=
  Ioo (waveBlockStart m i).val (((i.val+1 : ℕ) : ℝ)/(m : ℝ))

theorem waveSlabTime_subset {m : ℕ} (hm : 0 < m) (i : Fin m) :
    waveSlabTime m i ⊆ Ioo (0 : ℝ) 1 := by
  intro t ht
  have hu : (((i.val+1 : ℕ) : ℝ)/(m : ℝ)) ≤ 1 := by
    apply (div_le_iff₀ (by exact_mod_cast hm : (0 : ℝ) < m)).mpr
    rw [one_mul]
    exact_mod_cast Nat.succ_le_of_lt i.isLt
  exact ⟨lt_of_le_of_lt (waveBlockStart m i).property.1 ht.1, ht.2.trans_le hu⟩

/-- Inside a slab the source is the product of the fixed spatial
potential on that slab and the ambient solution. -/
theorem frozenWaveSource_eq_on_slab {m : ℕ} (hm : 0 < m) {R B : ℝ}
    (hR : 0 < R) (hB : 0 ≤ B) {w : ℝ → ℝ} (hw : 0 ≤ w (1/(m : ℝ)))
    {V : UnitTime → ℝ → ℝ}
    (hV : Measurable (fun q : UnitTime × ℝ => V q.1 q.2))
    (hV0 : ∀ t x, 0 ≤ V t x) (hVB : ∀ t x, V t x ≤ B)
    (i : Fin m) {t : ℝ} (ht : t ∈ waveSlabTime m i) :
    frozenWaveSource m hm w V R t =
      frozenWaveBlock m w V i * frozenWaveAmbient m hm w V R t := by
  have h := waveSlabTime_subset hm i ht
  let u : UnitTime := ⟨t,h.1.le,h.2.le⟩
  have hb : u.val ∈ Ico (waveBlockStart m i).val (((i.val+1 : ℕ) : ℝ)/(m : ℝ)) :=
    ⟨ht.1.le,ht.2⟩
  rw [show t = u.val from rfl, frozenWaveSource_eq_ambient hm hR hB hw hV hV0 hVB u,
    waveBlockIndex_eq_of_mem_block hm i u hb]

theorem continuousOn_frozenWaveSource_slab {m : ℕ} (hm : 0 < m) {R B : ℝ}
    (hR : 0 < R) (hB : 0 ≤ B) {w : ℝ → ℝ} (hw : 0 ≤ w (1/(m : ℝ)))
    {V : UnitTime → ℝ → ℝ}
    (hV : Measurable (fun q : UnitTime × ℝ => V q.1 q.2))
    (hV0 : ∀ t x, 0 ≤ V t x) (hVB : ∀ t x, V t x ≤ B)
    (hVc : ∀ t, ContDiff ℝ 1 (V t)) (i : Fin m) :
    ContinuousOn (fun q : ℝ × ℝ => frozenWaveSource m hm w V R q.1 q.2)
      (waveSlabTime m i ×ˢ univ) := by
  obtain ⟨hH,hC,_⟩ := frozenWaveSource_spec hm hR hB hw hV hV0 hVB
    (fun t => (hVc t).continuous)
  have hU := continuous_frozenWaveAmbient (R := R) (w := w) (V := V) hm hH hC
  have hW : Continuous (fun q : ℝ × ℝ => frozenWaveBlock m w V i q.2) :=
    (frozenWaveBlock_contDiff_one w hVc i).continuous.comp continuous_snd
  apply (hW.mul hU).continuousOn.congr
  intro q hq
  change frozenWaveSource m hm w V R q.1 q.2 =
    frozenWaveBlock m w V i q.2 * frozenWaveAmbient m hm w V R q.1 q.2
  rw [frozenWaveSource_eq_on_slab hm hR hB hw hV hV0 hVB i hq.1, Pi.mul_apply]

private noncomputable def edgeCombination (R : ℝ) (g : ℝ → ℝ)
    (H : ℝ → ℝ → ℝ) (a b c d t x : ℝ) : ℝ :=
  a*g (x+R*t)+b*g (x-R*t)+c*waveConeEdge R H t x+d*waveConeEdge (-R) H t x

private theorem hasDerivAt_edgeCombination_space {R : ℝ} {g : ℝ → ℝ}
    {H Hx : ℝ → ℝ → ℝ} {t x : ℝ}
    (hgp : HasDerivAt g (deriv g (x+R*t)) (x+R*t))
    (hgm : HasDerivAt g (deriv g (x-R*t)) (x-R*t))
    (hp : HasDerivAt (waveConeEdge R H t) (waveConeEdge R Hx t x) x)
    (hm : HasDerivAt (waveConeEdge (-R) H t) (waveConeEdge (-R) Hx t x) x)
    (a b c d : ℝ) :
    HasDerivAt (edgeCombination R g H a b c d t)
      (edgeCombination R (deriv g) Hx a b c d t x) x := by
  have h1 := hgp.comp x ((hasDerivAt_id x).add_const (R*t))
  have h2 := hgm.comp x ((hasDerivAt_id x).sub_const (R*t))
  unfold edgeCombination
  simpa only [Function.comp_def,id_eq,mul_one] using
    (((h1.const_mul a).fun_add (h2.const_mul b)).fun_add (hp.const_mul c)).fun_add
      (hm.const_mul d)

private theorem hasDerivAt_edgeCombination_time {R : ℝ} {g : ℝ → ℝ}
    {H Hx : ℝ → ℝ → ℝ} {t x : ℝ}
    (hgp : HasDerivAt g (deriv g (x+R*t)) (x+R*t))
    (hgm : HasDerivAt g (deriv g (x-R*t)) (x-R*t))
    (hp : HasDerivAt (fun t => waveConeEdge R H t x)
      (H t x+R*waveConeEdge R Hx t x) t)
    (hm : HasDerivAt (fun t => waveConeEdge (-R) H t x)
      (H t x+(-R)*waveConeEdge (-R) Hx t x) t)
    (a b c d : ℝ) :
    HasDerivAt (fun t => edgeCombination R g H a b c d t x)
      (edgeCombination R (deriv g) Hx (a*R) (b*(-R)) (c*R) (d*(-R)) t x +
        (c+d)*H t x) t := by
  have h1 := hgp.comp t (((hasDerivAt_id t).const_mul R).const_add x)
  have h2 := hgm.comp t ((hasDerivAt_const t x).fun_sub ((hasDerivAt_id t).const_mul R))
  have hd := (((h1.const_mul a).fun_add (h2.const_mul b)).fun_add (hp.const_mul c)).fun_add
    (hm.const_mul d)
  simp only [Function.comp_def,id_eq,mul_one,zero_sub] at hd
  have he : edgeCombination R (deriv g) Hx (a*R) (b*(-R)) (c*R) (d*(-R)) t x +
      (c+d)*H t x =
      a*(deriv g (x+R*t)*R)+b*(deriv g (x-R*t)*(-R))+
        c*(H t x+R*waveConeEdge R Hx t x)+d*(H t x+(-R)*waveConeEdge (-R) Hx t x) := by
    unfold edgeCombination
    ring
  rw [he]
  exact hd

private theorem continuous_edgeCombination {R : ℝ} {g : ℝ → ℝ} {H : ℝ → ℝ → ℝ}
    (hg : Continuous g)
    (hp : Continuous (fun q : ℝ × ℝ => waveConeEdge R H q.1 q.2))
    (hm : Continuous (fun q : ℝ × ℝ => waveConeEdge (-R) H q.1 q.2))
    (a b c d : ℝ) :
    Continuous (fun q : ℝ × ℝ => edgeCombination R g H a b c d q.1 q.2) := by
  have h1 : Continuous (fun q : ℝ × ℝ => g (q.2+R*q.1)) := hg.comp (by fun_prop)
  have h2 : Continuous (fun q : ℝ × ℝ => g (q.2-R*q.1)) := hg.comp (by fun_prop)
  exact (((continuous_const.mul h1).add (continuous_const.mul h2)).add
    (continuous_const.mul hp)).add (continuous_const.mul hm)

private theorem frozenWaveAmbient_partialProfiles {m : ℕ} (hm : 0 < m) {R B : ℝ}
    (hR : 0 < R) (hB : 0 ≤ B) {w : ℝ → ℝ} (hw : 0 ≤ w (1/(m : ℝ)))
    {V : UnitTime → ℝ → ℝ}
    (hV : Measurable (fun q : UnitTime × ℝ => V q.1 q.2))
    (hV0 : ∀ t x, 0 ≤ V t x) (hVB : ∀ t x, V t x ≤ B)
    (hVc : ∀ t, Continuous (V t)) :
    let U := frozenWaveAmbient m hm w V R
    let H := frozenWaveSource m hm w V R
    let g := deriv (waveCutoffProfile R)
    (fun t x => deriv (U t) x) = edgeCombination R g H (1/2) (1/2) (R/2) (-R/2) ∧
    (fun t x => deriv (fun s => U s x) t) = edgeCombination R g H (R/2) (-R/2) (R^2/2) (R^2/2) := by
  dsimp only
  constructor
  · funext t x
    rw [(frozenWaveAmbient_firstDerivatives hm hR hB hw hV hV0 hVB hVc t x).1.deriv]
    unfold edgeCombination
    ring
  · funext t x
    rw [(frozenWaveAmbient_firstDerivatives hm hR hB hw hV hV0 hVB hVc t x).2.deriv]
    unfold edgeCombination
    ring

private theorem second_edgeProfiles {R : ℝ} {U H Hx : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hP : (fun t x => deriv (U t) x) = edgeCombination R g H (1/2) (1/2) (R/2) (-R/2))
    (hT : (fun t x => deriv (fun s => U s x) t) =
      edgeCombination R g H (R/2) (-R/2) (R^2/2) (R^2/2))
    (hg : Differentiable ℝ g) {t x : ℝ}
    (hxp : HasDerivAt (waveConeEdge R H t) (waveConeEdge R Hx t x) x)
    (hxm : HasDerivAt (waveConeEdge (-R) H t) (waveConeEdge (-R) Hx t x) x)
    (htp : HasDerivAt (fun t => waveConeEdge R H t x)
      (H t x+R*waveConeEdge R Hx t x) t)
    (htm : HasDerivAt (fun t => waveConeEdge (-R) H t x)
      (H t x+(-R)*waveConeEdge (-R) Hx t x) t) :
    let XX := edgeCombination R (deriv g) Hx (1/2) (1/2) (R/2) (-R/2) t x
    let XT := edgeCombination R (deriv g) Hx (R/2) (-R/2) (R^2/2) (R^2/2) t x
    HasDerivAt (deriv (U t)) XX x ∧
    HasDerivAt (fun s => deriv (U s) x) XT t ∧
    HasDerivAt (fun y => deriv (fun s => U s y) t) XT x ∧
    HasDerivAt (fun s => deriv (fun v => U v x) s) (R^2*(XX+H t x)) t := by
  dsimp only
  have hgp := (hg (x+R*t)).hasDerivAt
  have hgm := (hg (x-R*t)).hasDerivAt
  constructor
  · rw [show deriv (U t) = edgeCombination R g H (1/2) (1/2) (R/2) (-R/2) t from
      congrFun hP t]
    exact hasDerivAt_edgeCombination_space hgp hgm hxp hxm _ _ _ _
  · constructor
    · rw [show (fun s => deriv (U s) x) =
        (fun s => edgeCombination R g H (1/2) (1/2) (R/2) (-R/2) s x) from
        funext fun s => congrFun (congrFun hP s) x]
      have h := hasDerivAt_edgeCombination_time hgp hgm htp htm (1/2) (1/2) (R/2) (-R/2)
      convert h using 1
      unfold edgeCombination
      ring
    · constructor
      · rw [show (fun y => deriv (fun s => U s y) t) =
          edgeCombination R g H (R/2) (-R/2) (R^2/2) (R^2/2) t from congrFun hT t]
        exact hasDerivAt_edgeCombination_space hgp hgm hxp hxm _ _ _ _
      · rw [show (fun s => deriv (fun v => U v x) s) =
          (fun s => edgeCombination R g H (R/2) (-R/2) (R^2/2) (R^2/2) s x) from
          funext fun s => congrFun (congrFun hT s) x]
        have h := hasDerivAt_edgeCombination_time hgp hgm htp htm (R/2) (-R/2) (R^2/2) (R^2/2)
        convert h using 1
        unfold edgeCombination
        ring

/-- On the open slab the mixed derivatives agree and the ambient wave
solution satisfies the wave equation with the potential of that slab. -/
theorem frozenWaveAmbient_slabSecondDerivatives {m : ℕ} (hm : 0 < m) {R B : ℝ}
    (hR : 0 < R) (hB : 0 ≤ B) {w : ℝ → ℝ} (hw : 0 ≤ w (1/(m : ℝ)))
    {V : UnitTime → ℝ → ℝ}
    (hV : Measurable (fun q : UnitTime × ℝ => V q.1 q.2))
    (hV0 : ∀ t x, 0 ≤ V t x) (hVB : ∀ t x, V t x ≤ B)
    (hVc : ∀ t, ContDiff ℝ 1 (V t)) (i : Fin m) {t : ℝ} (ht : t ∈ waveSlabTime m i) (x : ℝ) :
    let U := frozenWaveAmbient m hm w V R
    let Hx := fun s => deriv (frozenWaveSource m hm w V R s)
    let g := deriv (deriv (waveCutoffProfile R))
    let mixed := R/2*(g (x+R*t)-g (x-R*t)) +
      R^2/2*(waveConeEdge R Hx t x+waveConeEdge (-R) Hx t x)
    HasDerivAt (fun s => deriv (U s) x) mixed t ∧
    HasDerivAt (fun y => deriv (fun s => U s y) t) mixed x ∧
    HasDerivAt (fun s => deriv (fun v => U v x) s)
      (R^2*(deriv (deriv (U t)) x+frozenWaveBlock m w V i x*U t x)) t := by
  dsimp only
  obtain ⟨U,hU⟩ : ∃ U : ℝ → ℝ → ℝ, U = frozenWaveAmbient m hm w V R := ⟨_,rfl⟩
  obtain ⟨H,hH⟩ : ∃ H : ℝ → ℝ → ℝ, H = frozenWaveSource m hm w V R := ⟨_,rfl⟩
  rw [← hU, ← hH]
  let g := deriv (waveCutoffProfile R)
  have hg : Differentiable ℝ g :=
    (ContDiff.deriv' (n := 1) ((waveCutoffProfile_smooth R).of_le (by simp))).differentiable (by simp)
  have hSpec := frozenWaveSource_spec hm hR hB hw hV hV0 hVB (fun t => (hVc t).continuous)
  have hSpecx := frozenWaveSource_spatialDeriv_spec hm hR hB hw hV hV0 hVB hVc
  have hBox := continuousOn_frozenWaveSource_slab hm hR hB hw hV hV0 hVB hVc i
  have hProf := frozenWaveAmbient_partialProfiles hm hR hB hw hV hV0 hVB (fun t => (hVc t).continuous)
  dsimp only at hProf
  rw [← hH] at hSpec hSpecx hBox hProf
  rw [← hU] at hProf
  obtain ⟨hM,hN,_⟩ := hSpec
  obtain ⟨hMx,⟨C,hNx⟩,hCx⟩ := hSpecx
  have hD (s y : ℝ) : HasDerivAt (H s) (deriv (H s) y) y :=
    ((hCx s).differentiable (by simp) y).hasDerivAt
  have hCx' (s : ℝ) : Continuous (deriv (H s)) := (contDiff_one_iff_deriv.mp (hCx s)).2
  have hxp := hasDerivAt_waveConeEdge_space hM hN hMx hNx hD R t x
  have hxm := hasDerivAt_waveConeEdge_space hM hN hMx hNx hD (-R) t x
  have htime (c : ℝ) :=
    hasDerivAt_waveConeEdge_time hM hN hMx hNx hD hCx' (S := waveSlabTime m i)
      isOpen_Ioo (waveSlabTime_subset hm i) hBox c ht x
  obtain ⟨hxx,hxt,htx,htt⟩ := second_edgeProfiles hProf.1 hProf.2 hg hxp hxm (htime R) (htime (-R))
  have hmix : edgeCombination R (deriv g) (fun s => deriv (H s))
      (R/2) (-R/2) (R^2/2) (R^2/2) t x =
      R/2*(deriv g (x+R*t)-deriv g (x-R*t)) +
        R^2/2*(waveConeEdge R (fun s => deriv (H s)) t x+
          waveConeEdge (-R) (fun s => deriv (H s)) t x) := by
    unfold edgeCombination
    ring
  rw [hmix] at hxt htx
  refine ⟨hxt,htx,?_⟩
  have hsource : H t x = frozenWaveBlock m w V i x*U t x := by
    rw [hH, hU, frozenWaveSource_eq_on_slab hm hR hB hw hV hV0 hVB i ht, Pi.mul_apply]
  rw [← hxx.deriv, hsource] at htt
  exact htt

private theorem partialLinearMap_eq (a b : ℝ) :
    partialLinearMap a b = a • ContinuousLinearMap.fst ℝ ℝ ℝ +
      b • ContinuousLinearMap.snd ℝ ℝ ℝ := by
  apply ContinuousLinearMap.ext
  intro p
  rw [partialLinearMap_apply]
  rfl

private theorem contDiffOn_succ_of_partials {n : ℕ} {S : Set (ℝ × ℝ)}
    (hS : IsOpen S) {f A B : ℝ → ℝ → ℝ}
    (ht : ∀ p ∈ S, HasDerivAt (fun t => f t p.2) (A p.1 p.2) p.1)
    (hx : ∀ p ∈ S, HasDerivAt (f p.1) (B p.1 p.2) p.2)
    (hA : ContDiffOn ℝ n (fun p : ℝ × ℝ => A p.1 p.2) S)
    (hB : ContDiffOn ℝ n (fun p : ℝ × ℝ => B p.1 p.2) S) :
    ContDiffOn ℝ ((n : WithTop ℕ∞)+1) (fun p : ℝ × ℝ => f p.1 p.2) S := by
  have hd (p : ℝ × ℝ) (hp : p ∈ S) :
      HasFDerivAt (fun q : ℝ × ℝ => f q.1 q.2) (partialLinearMap (A p.1 p.2) (B p.1 p.2)) p := by
    have he : ∀ᶠ q : ℝ × ℝ in 𝓝 p, q ∈ S := hS.mem_nhds hp
    exact hasFDerivAt_of_continuousPartials (he.mono ht) (he.mono hx)
      (hA.continuousOn.continuousAt he) (hB.continuousOn.continuousAt he)
  refine (contDiffOn_succ_iff_fderiv_of_isOpen hS).mpr ⟨?_, ?_, ?_⟩
  · exact fun p hp => (hd p hp).differentiableAt.differentiableWithinAt
  · simp
  · exact ((hA.smul contDiffOn_const).add (hB.smul contDiffOn_const)).congr
      fun p hp => (hd p hp).fderiv.trans (partialLinearMap_eq _ _)

private theorem wave_contDiffOn_two_of_secondPartials {S : Set (ℝ × ℝ)} (hS : IsOpen S)
    {U X M T : ℝ → ℝ → ℝ}
    (ht : ∀ p ∈ S, HasDerivAt (fun t => U t p.2) (deriv (fun t => U t p.2) p.1) p.1)
    (hx : ∀ p ∈ S, HasDerivAt (U p.1) (deriv (U p.1) p.2) p.2)
    (hxx : ∀ p ∈ S, HasDerivAt (deriv (U p.1)) (X p.1 p.2) p.2)
    (hxt : ∀ p ∈ S, HasDerivAt (fun t => deriv (U t) p.2) (M p.1 p.2) p.1)
    (htx : ∀ p ∈ S, HasDerivAt (fun x => deriv (fun t => U t x) p.1) (M p.1 p.2) p.2)
    (htt : ∀ p ∈ S, HasDerivAt (fun t => deriv (fun s => U s p.2) t) (T p.1 p.2) p.1)
    (hX : ContinuousOn (fun p : ℝ × ℝ => X p.1 p.2) S)
    (hM : ContinuousOn (fun p : ℝ × ℝ => M p.1 p.2) S)
    (hT : ContinuousOn (fun p : ℝ × ℝ => T p.1 p.2) S) :
    ContDiffOn ℝ 2 (fun p : ℝ × ℝ => U p.1 p.2) S := by
  have ht' : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => deriv (fun t => U t p.2) p.1) S := by
    simpa only [Nat.cast_zero,zero_add] using
      contDiffOn_succ_of_partials (n := 0) (f := fun t x => deriv (fun s => U s x) t)
        (A := T) (B := M) hS htt htx (contDiffOn_zero.mpr hT) (contDiffOn_zero.mpr hM)
  have hx' : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => deriv (U p.1) p.2) S := by
    simpa only [Nat.cast_zero,zero_add] using
      contDiffOn_succ_of_partials (n := 0) (f := fun t x => deriv (U t) x)
        (A := M) (B := X) hS hxt hxx (contDiffOn_zero.mpr hM) (contDiffOn_zero.mpr hX)
  simpa only [Nat.cast_one,one_add_one_eq_two] using
    contDiffOn_succ_of_partials (n := 1) (f := U) (A := fun t x => deriv (fun s => U s x) t)
      (B := fun t x => deriv (U t) x) hS ht hx ht' hx'

/-- The ambient representative of the frozen solution is C² on each
open time slab times the whole line. -/
theorem frozenWaveAmbient_contDiffOn_slab {m : ℕ} (hm : 0 < m) {R B : ℝ}
    (hR : 0 < R) (hB : 0 ≤ B) {w : ℝ → ℝ} (hw : 0 ≤ w (1/(m : ℝ)))
    {V : UnitTime → ℝ → ℝ}
    (hV : Measurable (fun q : UnitTime × ℝ => V q.1 q.2))
    (hV0 : ∀ t x, 0 ≤ V t x) (hVB : ∀ t x, V t x ≤ B)
    (hVc : ∀ t, ContDiff ℝ 1 (V t)) (i : Fin m) :
    ContDiffOn ℝ 2 (fun q : ℝ × ℝ => frozenWaveAmbient m hm w V R q.1 q.2)
      (waveSlabTime m i ×ˢ univ) := by
  obtain ⟨U,hU⟩ : ∃ U : ℝ → ℝ → ℝ, U = frozenWaveAmbient m hm w V R := ⟨_,rfl⟩
  obtain ⟨H,hH⟩ : ∃ H : ℝ → ℝ → ℝ, H = frozenWaveSource m hm w V R := ⟨_,rfl⟩
  rw [← hU]
  let Hx (s : ℝ) := deriv (H s)
  let g := deriv (deriv (waveCutoffProfile R))
  let X := edgeCombination R g Hx (1/2) (1/2) (R/2) (-R/2)
  let M := edgeCombination R g Hx (R/2) (-R/2) (R^2/2) (R^2/2)
  let S := waveSlabTime m i ×ˢ (univ : Set ℝ)
  have hS : IsOpen S := isOpen_Ioo.prod isOpen_univ
  have hSrc := frozenWaveSource_spatialDeriv_spec hm hR hB hw hV hV0 hVB hVc
  rw [← hH] at hSrc
  obtain ⟨hmeas,⟨C,hC⟩,hCx⟩ := hSrc
  have hCx' (s : ℝ) : Continuous (Hx s) := (contDiff_one_iff_deriv.mp (hCx s)).2
  have hg : Continuous g := by
    have hχ : ContDiff ℝ (1+1) (waveCutoffProfile R) :=
      (waveCutoffProfile_smooth R).of_le (by simp)
    exact (contDiff_one_iff_deriv.mp (ContDiff.deriv' hχ)).2
  have hp := continuous_waveConeEdge hmeas hC hCx' R
  have hn := continuous_waveConeEdge hmeas hC hCx' (-R)
  have hX : Continuous (fun p : ℝ × ℝ => X p.1 p.2) :=
    continuous_edgeCombination hg hp hn _ _ _ _
  have hM : Continuous (fun p : ℝ × ℝ => M p.1 p.2) :=
    continuous_edgeCombination hg hp hn _ _ _ _
  have hBox := continuousOn_frozenWaveSource_slab hm hR hB hw hV hV0 hVB hVc i
  rw [← hH] at hBox
  have hT : ContinuousOn (fun p : ℝ × ℝ => R^2*(X p.1 p.2+H p.1 p.2)) S :=
    continuousOn_const.mul (hX.continuousOn.add hBox)
  have hderiv (t x : ℝ) :
      HasDerivAt (U t) (deriv (U t) x) x ∧
        HasDerivAt (fun s => U s x) (deriv (fun s => U s x) t) t := by
    rw [hU]
    obtain ⟨hx,ht⟩ := frozenWaveAmbient_firstDerivatives hm hR hB hw hV hV0 hVB
      (fun s => (hVc s).continuous) t x
    exact ⟨hx.deriv ▸ hx, ht.deriv ▸ ht⟩
  have hxx (p : ℝ × ℝ) (hp' : p ∈ S) : HasDerivAt (deriv (U p.1)) (X p.1 p.2) p.2 := by
    have hb := waveSlabTime_subset hm i hp'.1
    let τ : UnitTime := ⟨p.1,hb.1.le,hb.2.le⟩
    have he : U p.1 = frozenWaveSolution m hm w V R τ := by
      rw [hU]
      exact funext (frozenWaveAmbient_eq_solution hm hR hB hw hV hV0 hVB τ)
    rw [he]
    have hd := frozenWaveSolution_secondSpatialDerivative hm hR hB hw hV hV0 hVB hVc τ p.2
    dsimp only at hd
    rw [← hH] at hd
    convert hd using 1
    unfold X edgeCombination
    ring
  have hrest (p : ℝ × ℝ) (hp' : p ∈ S) :
      HasDerivAt (fun t => deriv (U t) p.2) (M p.1 p.2) p.1 ∧
      HasDerivAt (fun x => deriv (fun t => U t x) p.1) (M p.1 p.2) p.2 ∧
      HasDerivAt (fun t => deriv (fun s => U s p.2) t) (R^2*(X p.1 p.2+H p.1 p.2)) p.1 := by
    have hd := frozenWaveAmbient_slabSecondDerivatives hm hR hB hw hV hV0 hVB hVc i hp'.1 p.2
    dsimp only at hd
    rw [← hU,← hH] at hd
    have hsource : H p.1 p.2 = frozenWaveBlock m w V i p.2*U p.1 p.2 := by
      rw [hH,hU,frozenWaveSource_eq_on_slab hm hR hB hw hV hV0 hVB i hp'.1,Pi.mul_apply]
    have he : M p.1 p.2 = R/2*(g (p.2+R*p.1)-g (p.2-R*p.1)) +
        R^2/2*(waveConeEdge R Hx p.1 p.2+waveConeEdge (-R) Hx p.1 p.2) := by
      unfold M edgeCombination
      ring
    rw [he]
    refine ⟨hd.1,hd.2.1,?_⟩
    rw [← (hxx p hp').deriv, hsource]
    exact hd.2.2
  exact wave_contDiffOn_two_of_secondPartials (U := U) (X := X) (M := M)
    (T := fun t x => R^2*(X t x+H t x)) hS
    (fun p _ => (hderiv p.1 p.2).2) (fun p _ => (hderiv p.1 p.2).1) hxx
    (fun p hp => (hrest p hp).1) (fun p hp => (hrest p hp).2.1) (fun p hp => (hrest p hp).2.2)
    hX.continuousOn hM.continuousOn hT

/-- The ambient representative is C¹, giving a C¹ extension of the
frozen solution on the closed unit time interval. -/
theorem frozenWaveAmbient_contDiff_one {m : ℕ} (hm : 0 < m) {R B : ℝ}
    (hR : 0 < R) (hB : 0 ≤ B) {w : ℝ → ℝ} (hw : 0 ≤ w (1/(m : ℝ)))
    {V : UnitTime → ℝ → ℝ}
    (hV : Measurable (fun q : UnitTime × ℝ => V q.1 q.2))
    (hV0 : ∀ t x, 0 ≤ V t x) (hVB : ∀ t x, V t x ≤ B)
    (hVc : ∀ t, Continuous (V t)) :
    ContDiff ℝ 1 (fun q : ℝ × ℝ => frozenWaveAmbient m hm w V R q.1 q.2) := by
  obtain ⟨U,hU⟩ : ∃ U : ℝ → ℝ → ℝ, U = frozenWaveAmbient m hm w V R := ⟨_,rfl⟩
  rw [← hU, ← contDiffOn_univ]
  have h (t x : ℝ) : HasDerivAt (U t) (deriv (U t) x) x ∧
      HasDerivAt (fun s => U s x) (deriv (fun s => U s x) t) t := by
    rw [hU]
    obtain ⟨hx,ht⟩ := frozenWaveAmbient_firstDerivatives hm hR hB hw hV hV0 hVB hVc t x
    exact ⟨hx.deriv ▸ hx, ht.deriv ▸ ht⟩
  have hcont := frozenWaveAmbient_continuous_firstPartials hm hR hB hw hV hV0 hVB hVc
  rw [← hU] at hcont
  simpa only [Nat.cast_zero,zero_add] using
    contDiffOn_succ_of_partials (n := 0) (f := U) (A := fun t x => deriv (fun s => U s x) t)
      (B := fun t x => deriv (U t) x) isOpen_univ
      (fun p _ => (h p.1 p.2).2) (fun p _ => (h p.1 p.2).1)
      (contDiffOn_zero.mpr hcont.2.continuousOn) (contDiffOn_zero.mpr hcont.1.continuousOn)

/-- The original frozen solution, extended by zero in time, is C²
on each open time slab times the whole line. -/
theorem frozenWaveSolution_contDiffOn_slab {m : ℕ} (hm : 0 < m) {R B : ℝ}
    (hR : 0 < R) (hB : 0 ≤ B) {w : ℝ → ℝ} (hw : 0 ≤ w (1/(m : ℝ)))
    {V : UnitTime → ℝ → ℝ}
    (hV : Measurable (fun q : UnitTime × ℝ => V q.1 q.2))
    (hV0 : ∀ t x, 0 ≤ V t x) (hVB : ∀ t x, V t x ≤ B)
    (hVc : ∀ t, ContDiff ℝ 1 (V t)) (i : Fin m) :
    ContDiffOn ℝ 2 (extendUnitPotential (frozenWaveSolution m hm w V R))
      (waveSlabTime m i ×ˢ univ) := by
  apply (frozenWaveAmbient_contDiffOn_slab hm hR hB hw hV hV0 hVB hVc i).congr
  intro p hp
  have h := waveSlabTime_subset hm i hp.1
  have hp' : p.1 ∈ Icc (0 : ℝ) 1 := ⟨h.1.le,h.2.le⟩
  simp only [extendUnitPotential,dite_eq_left hp']
  exact (frozenWaveAmbient_eq_solution hm hR hB hw hV hV0 hVB ⟨p.1,hp'⟩ p.2).symm

private theorem hasDerivAt_integral_continuous_spatialPartials {T M : ℝ → ℝ → ℝ}
    (hT : Continuous (fun p : ℝ × ℝ => T p.1 p.2))
    (hM : Continuous (fun p : ℝ × ℝ => M p.1 p.2))
    (hD : ∀ s y, HasDerivAt (T s) (M s y) y) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    HasDerivAt (fun y => ∫ s in (0 : ℝ)..t, T s y) (∫ s in (0 : ℝ)..t, M s x) x := by
  let K := Icc (0 : ℝ) t ×ˢ Icc (x-1) (x+1)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hM.continuousOn
  let μ := (volume : Measure ℝ).restrict (Ioc 0 t)
  have hTc (y : ℝ) : Continuous (fun s => T s y) :=
    hT.comp (continuous_id.prodMk continuous_const)
  have hMc (y : ℝ) : Continuous (fun s => M s y) :=
    hM.comp (continuous_id.prodMk continuous_const)
  have hTi : Integrable (fun s => T s x) μ := ((hTc x).intervalIntegrable (μ := volume) 0 t).1
  have hb : ∀ᵐ s ∂μ, ∀ y ∈ Ioo (x-1) (x+1), ‖M s y‖ ≤ C := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (0 : ℝ) t) measurableSet_Ioc] with s hs
    intro y hy
    exact hC (s,y) ⟨⟨hs.1.le,hs.2⟩,⟨hy.1.le,hy.2.le⟩⟩
  simp only [intervalIntegral.integral_of_le ht]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun y s => T s y)
    (F' := fun y s => M s y) (Ioo_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun y => (hTc y).aestronglyMeasurable) hTi
    (hMc x).aestronglyMeasurable hb (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    (Eventually.of_forall fun s y _ => hD s y)).2

private theorem hasDerivWithinAt_commuted_continuousPartials {U T M : ℝ → ℝ → ℝ}
    (hT : Continuous (fun p : ℝ × ℝ => T p.1 p.2))
    (hM : Continuous (fun p : ℝ × ℝ => M p.1 p.2))
    (hDt : ∀ s y, HasDerivAt (fun t => U t y) (T s y) s)
    (hDs : ∀ s y, DifferentiableAt ℝ (U s) y)
    (hD : ∀ s y, HasDerivAt (T s) (M s y) y)
    (t : UnitTime) (x : ℝ) :
    HasDerivWithinAt (fun s => deriv (U s) x) (M t.val x) (Icc 0 1) t.val := by
  have he (s : ℝ) (hs : 0 ≤ s) :
      deriv (U s) x = deriv (U 0) x + ∫ τ in (0 : ℝ)..s, M τ x := by
    have hsplit : (fun y => ∫ τ in (0 : ℝ)..s, T τ y) = fun y => U s y-U 0 y := by
      funext y
      have hc : Continuous (fun τ => T τ y) := hT.comp (continuous_id.prodMk continuous_const)
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => hDt τ y)
        (hc.intervalIntegrable _ _)
    have hd := hasDerivAt_integral_continuous_spatialPartials hT hM hD hs x
    rw [hsplit] at hd
    have hderiv := ((hDs s x).hasDerivAt.fun_sub (hDs 0 x).hasDerivAt).unique hd
    linarith
  have hMc : Continuous (fun s => M s x) := hM.comp (continuous_id.prodMk continuous_const)
  have hfd := intervalIntegral.integral_hasDerivAt_right
    (hMc.intervalIntegrable (μ := volume) 0 t.val)
    hMc.stronglyMeasurable.stronglyMeasurableAtFilter hMc.continuousAt
  exact (hfd.const_add (deriv (U 0) x)).hasDerivWithinAt.congr_of_mem
    (fun s hs => he s hs.1) t.property

/-- Both mixed derivatives have the same continuous formula throughout
unit time. The time partial is taken within the closed interval. -/
theorem frozenWaveAmbient_mixedDerivatives {m : ℕ} (hm : 0 < m) {R B : ℝ}
    (hR : 0 < R) (hB : 0 ≤ B) {w : ℝ → ℝ} (hw : 0 ≤ w (1/(m : ℝ)))
    {V : UnitTime → ℝ → ℝ}
    (hV : Measurable (fun q : UnitTime × ℝ => V q.1 q.2))
    (hV0 : ∀ t x, 0 ≤ V t x) (hVB : ∀ t x, V t x ≤ B)
    (hVc : ∀ t, ContDiff ℝ 1 (V t)) :
    let U := frozenWaveAmbient m hm w V R
    let Hx := fun s => deriv (frozenWaveSource m hm w V R s)
    let g := deriv (deriv (waveCutoffProfile R))
    let M := fun t x => R/2*(g (x+R*t)-g (x-R*t)) +
      R^2/2*(waveConeEdge R Hx t x+waveConeEdge (-R) Hx t x)
    Continuous (fun q : UnitTime × ℝ => M q.1.val q.2) ∧
    ∀ (t : UnitTime) (x : ℝ),
      HasDerivWithinAt (fun s => deriv (U s) x) (M t.val x) (Icc 0 1) t.val ∧
      HasDerivAt (fun y => deriv (fun s => U s y) t.val) (M t.val x) x := by
  dsimp only
  obtain ⟨U,hU⟩ : ∃ U : ℝ → ℝ → ℝ, U = frozenWaveAmbient m hm w V R := ⟨_,rfl⟩
  obtain ⟨H,hH⟩ : ∃ H : ℝ → ℝ → ℝ, H = frozenWaveSource m hm w V R := ⟨_,rfl⟩
  rw [← hU,← hH]
  let Hx (s : ℝ) := deriv (H s)
  let g := deriv (waveCutoffProfile R)
  let T (t x : ℝ) := deriv (fun s => U s x) t
  let M := edgeCombination R (deriv g) Hx (R/2) (-R/2) (R^2/2) (R^2/2)
  have hg : ContDiff ℝ 1 g :=
    ContDiff.deriv' (n := 1) ((waveCutoffProfile_smooth R).of_le (by simp))
  have hSpec := frozenWaveSource_spec hm hR hB hw hV hV0 hVB (fun t => (hVc t).continuous)
  have hSpecx := frozenWaveSource_spatialDeriv_spec hm hR hB hw hV hV0 hVB hVc
  have hProf := frozenWaveAmbient_partialProfiles hm hR hB hw hV hV0 hVB (fun t => (hVc t).continuous)
  dsimp only at hProf
  rw [← hH] at hSpec hSpecx hProf
  rw [← hU] at hProf
  obtain ⟨hM,hN,hC⟩ := hSpec
  obtain ⟨hMx,⟨C,hNx⟩,hCx⟩ := hSpecx
  have hD (s y : ℝ) : HasDerivAt (H s) (Hx s y) y :=
    ((hCx s).differentiable (by simp) y).hasDerivAt
  have hcX (s : ℝ) : Continuous (Hx s) := (contDiff_one_iff_deriv.mp (hCx s)).2
  have hconT : Continuous (fun q : ℝ × ℝ => T q.1 q.2) := by
    unfold T
    rw [hU]
    exact (frozenWaveAmbient_continuous_firstPartials hm hR hB hw hV hV0 hVB
      (fun t => (hVc t).continuous)).2
  have hconM : Continuous (fun q : ℝ × ℝ => M q.1 q.2) :=
    continuous_edgeCombination (contDiff_one_iff_deriv.mp hg).2
      (continuous_waveConeEdge hMx hNx hcX R) (continuous_waveConeEdge hMx hNx hcX (-R)) _ _ _ _
  have hDx (s y : ℝ) : HasDerivAt (T s) (M s y) y := by
    rw [show T s = edgeCombination R g H (R/2) (-R/2) (R^2/2) (R^2/2) s from congrFun hProf.2 s]
    have hd := hg.differentiable (by simp)
    exact hasDerivAt_edgeCombination_space (hd _).hasDerivAt (hd _).hasDerivAt
      (hasDerivAt_waveConeEdge_space hM hN hMx hNx hD R s y)
      (hasDerivAt_waveConeEdge_space hM hN hMx hNx hD (-R) s y) _ _ _ _
  have hUderiv (s y : ℝ) : HasDerivAt (fun t => U t y) (T s y) s ∧ DifferentiableAt ℝ (U s) y := by
    unfold T
    rw [hU]
    obtain ⟨hx,ht⟩ := frozenWaveAmbient_firstDerivatives hm hR hB hw hV hV0 hVB
      (fun t => (hVc t).continuous) s y
    exact ⟨ht.deriv ▸ ht,hx.differentiableAt⟩
  have he (t x : ℝ) : M t x = R/2*(deriv g (x+R*t)-deriv g (x-R*t)) +
      R^2/2*(waveConeEdge R Hx t x+waveConeEdge (-R) Hx t x) := by
    unfold M edgeCombination
    ring
  constructor
  · let inc (q : UnitTime × ℝ) : ℝ × ℝ := (q.1.val,q.2)
    have hic : Continuous inc := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
    have hc : Continuous (fun q : UnitTime × ℝ => M q.1.val q.2) := hconM.comp hic
    have hEq : (fun q : UnitTime × ℝ => M q.1.val q.2) = fun q =>
        R/2*(deriv g (q.2+R*q.1.val)-deriv g (q.2-R*q.1.val)) +
        R^2/2*(waveConeEdge R Hx q.1.val q.2+waveConeEdge (-R) Hx q.1.val q.2) :=
      funext fun q => he q.1.val q.2
    rw [hEq] at hc
    exact hc
  · intro t x
    have ht := hasDerivWithinAt_commuted_continuousPartials hconT hconM
      (fun s y => (hUderiv s y).1) (fun s y => (hUderiv s y).2) hDx t x
    have hx := hDx t.val x
    rw [he t.val x] at ht hx
    exact ⟨ht,hx⟩

end SWEColored
