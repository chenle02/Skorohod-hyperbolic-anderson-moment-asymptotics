module

public import SWEExactMomentsR6.DeterministicWaveProjection
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic

/-!
Unqualified numbered references are to the deterministic wave note, arXiv:2611.38873v1.
-/

@[expose] public section
set_option autoImplicit false

open MeasureTheory Set Filter SWER6Amplitude
open scoped Topology BigOperators

namespace SWEColored

private theorem monotoneOn_Icc_of_hasDerivAt_nonneg {f D : ℝ → ℝ} {a b : ℝ}
    (hf : Continuous f) (hD : ∀ t, HasDerivAt f (D t) t)
    (h : ∀ t ∈ Icc a b, 0 ≤ D t) : MonotoneOn f (Icc a b) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc a b) hf.continuousOn
  · exact fun t _ => (hD t).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [(hD t).deriv]
    exact h t (interior_subset ht)

/-- A C² scalar projection with q'' ≥ k²q grows by at least the
hyperbolic cosine when its initial slope is nonnegative. -/
theorem cosh_mul_le_of_second_derivative_lower {q : ℝ → ℝ} {a b k : ℝ}
    (hq : ContDiff ℝ 2 q) (hab : a ≤ b) (ha : 0 ≤ deriv q a)
    (h : ∀ t ∈ Icc a b, k^2*q t ≤ deriv (deriv q) t) :
    q a*Real.cosh (k*(b-a)) ≤ q b := by
  let z (t : ℝ) := deriv q t+k*q t
  let p (t : ℝ) := k*(t-a)
  have hq' := hq.differentiable (by norm_num)
  have hz' := (ContDiff.deriv' (n := 1) hq).differentiable (by norm_num)
  have hp (t : ℝ) : HasDerivAt p k t := by
    simpa only [p,id_eq,mul_one] using ((hasDerivAt_id t).sub_const a).const_mul k
  have hz (t : ℝ) : HasDerivAt z (deriv (deriv q) t+k*deriv q t) t :=
    (hz' t).hasDerivAt.fun_add (((hq' t).hasDerivAt).const_mul k)
  let F (t : ℝ) := Real.exp (-p t)*z t
  have hF (t : ℝ) : HasDerivAt F (Real.exp (-p t)*(deriv (deriv q) t-k^2*q t)) t := by
    have hh := ((hp t).neg.exp).fun_mul (hz t)
    have he : Real.exp (-p t)*(deriv (deriv q) t-k^2*q t) =
        Real.exp (-p t)*(-k)*z t+Real.exp (-p t)*(deriv (deriv q) t+k*deriv q t) := by
      dsimp [z]
      ring
    rw [he]
    exact hh
  have hMF : MonotoneOn F (Icc a b) := monotoneOn_Icc_of_hasDerivAt_nonneg
    (continuous_iff_continuousAt.mpr fun t => (hF t).continuousAt) hF
    (fun t ht => mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (h t ht)))
  have hp0 : p a=0 := by simp [p]
  have hMul (t : ℝ) (ht : t ∈ Icc a b) :
      Real.exp (p t)*(k*q a) ≤ z t := by
    have hFa : k*q a ≤ F a := by
      dsimp [F,z]
      rw [hp0,neg_zero,Real.exp_zero,one_mul]
      linarith
    have hh := mul_le_mul_of_nonneg_left
      (hFa.trans (hMF ⟨le_rfl,hab⟩ ht ht.1)) (Real.exp_pos (p t)).le
    change _ ≤ Real.exp (p t)*(Real.exp (-p t)*z t) at hh
    rwa [← mul_assoc (Real.exp (p t)) (Real.exp (-p t)) (z t),
      ← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul] at hh
  let G (t : ℝ) := Real.exp (p t)*q t-q a/2*(1+Real.exp (2*p t))
  have hG (t : ℝ) : HasDerivAt G
      (Real.exp (p t)*z t - (q a/2)*(Real.exp (2*p t)*(2*k))) t := by
    have ha := (hp t).exp.fun_mul (hq' t).hasDerivAt
    have hb := (((((hp t).const_mul 2).exp).const_add 1).const_mul (q a/2))
    have h := ha.fun_sub hb
    have he : Real.exp (p t)*z t = Real.exp (p t)*k*q t+Real.exp (p t)*deriv q t := by
      dsimp [z]
      ring
    rw [he]
    exact h
  have hMG : MonotoneOn G (Icc a b) := by
    apply monotoneOn_Icc_of_hasDerivAt_nonneg
      (continuous_iff_continuousAt.mpr fun t => (hG t).continuousAt) hG
    intro t ht
    apply sub_nonneg.mpr
    calc
      _ = Real.exp (p t)*(Real.exp (p t)*(k*q a)) := by
        rw [show 2*p t=p t+p t by ring,Real.exp_add]
        ring
      _ ≤ Real.exp (p t)*z t :=
        mul_le_mul_of_nonneg_left (hMul t ht) (Real.exp_pos _).le
  have hGa : G a=0 := by
    dsimp [G]
    rw [hp0,Real.exp_zero]
    norm_num
  have hGb : 0 ≤ G b := hGa ▸ hMG ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hab
  have h1 : Real.exp (p b)*Real.exp (-p b)=1 := by
    rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  have h2 : Real.exp (p b)*Real.exp (p b)=Real.exp (2*p b) := by
    rw [← Real.exp_add,← two_mul]
  apply (mul_le_mul_iff_of_pos_left (Real.exp_pos (p b))).mp
  calc
    Real.exp (p b)*(q a*Real.cosh (k*(b-a))) =
        q a/2*(Real.exp (p b)*Real.exp (p b)+Real.exp (p b)*Real.exp (-p b)) := by
      change Real.exp (p b)*(q a*Real.cosh (p b)) = _
      rw [Real.cosh_eq]
      ring
    _ = q a/2*(1+Real.exp (2*p b)) := by rw [h1,h2,add_comm (Real.exp (2*p b))]
    _ ≤ _ := sub_nonneg.mp hGb

/-- The right endpoint of a slab of the uniform time partition. -/
noncomputable def waveBlockEnd (m : ℕ) (i : Fin m) : UnitTime :=
  ⟨(((i.val+1 : ℕ) : ℝ)/(m : ℝ)), by
    have hm : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m from i.isLt.pos)
    exact ⟨by positivity,(div_le_one₀ hm).2 (by exact_mod_cast Nat.succ_le_of_lt i.isLt)⟩⟩

theorem waveBlockEnd_sub_start {m : ℕ} (i : Fin m) :
    (waveBlockEnd m i).val-(waveBlockStart m i).val = 1/(m : ℝ) := by
  change (((i.val+1 : ℕ) : ℝ)/(m : ℝ))-(i.val : ℝ)/(m : ℝ) = _
  rw [Nat.cast_add,Nat.cast_one,add_div,add_sub_cancel_left]

/-- The square-root rate of a lower-bound block uses the positive part
of the signed Dirichlet spectral value minus the modulus error. -/
noncomputable def waveLowerBlockRate (m : ℕ) (i : Fin m) (L : ℝ)
    (w : ℝ → ℝ) (V : UnitTime → ℝ → ℝ) : ℝ :=
  Real.sqrt (max (waveLowerBlockLambda m i L V-w (1/(m : ℝ))) 0)

/-- Equation (4.5) for the projection on a single block, including
the zero-rate case. -/
theorem waveLowerBlockProjection_growth {B R L : ℝ} (hL : 0 < L)
    {m : ℕ} (hm : 0 < m) {w : ℝ → ℝ} {V : UnitTime → ℝ → ℝ}
    (hw : WaveTimeModulus w) (hV : WavePotentialHypA B w V)
    (hR : 0 < R) (hB : 0 ≤ B) (i : Fin m)
    (ψ : WaveDirichletEigenfunction L (V (waveBlockStart m i)))
    (hMass : (∫ x, ψ.value x ∂waveIntervalMeasure L)=1) :
    (1/2)*Real.exp (R*(1/(m : ℝ))*waveLowerBlockRate m i L w V)*
        waveIntervalProjection R V L ψ.value (waveBlockStart m i) ≤
      waveIntervalProjection R V L ψ.value (waveBlockEnd m i) := by
  obtain ⟨Q,hQ,he,h0,hmono,hd,hLower⟩ :=
    waveLowerBlockProjection_exists_contDiff_extension hL hm hw hV hR hB i ψ hMass
  let a := (waveBlockStart m i).val
  let b := (waveBlockEnd m i).val
  have hwidth : b-a = 1/(m : ℝ) := waveBlockEnd_sub_start i
  have hab : a ≤ b := by
    apply sub_nonneg.mp
    rw [hwidth]
    positivity
  have hau : a ∈ Icc (0 : ℝ) 1 := (waveBlockStart m i).property
  have hbu : b ∈ Icc (0 : ℝ) 1 := (waveBlockEnd m i).property
  have hQa : 0 ≤ Q a := by
    have hh := hmono (show (0 : ℝ) ∈ Icc 0 1 by simp) hau hau.1
    linarith
  rw [← he (waveBlockStart m i),← he (waveBlockEnd m i)]
  let lam := waveLowerBlockLambda m i L V-w (1/(m : ℝ))
  by_cases hpos : 0 < lam
  · let k := R*waveLowerBlockRate m i L w V
    have hk2 : k^2 = R^2*lam := by
      change (R*Real.sqrt (max lam 0))^2=_
      rw [mul_pow,max_eq_left hpos.le,Real.sq_sqrt hpos.le]
    have hDeriv (t : ℝ) (ht : t ∈ Icc a b) : k^2*Q t ≤ deriv (deriv Q) t := by
      let τ : UnitTime := ⟨t,hau.1.trans ht.1,ht.2.trans hbu.2⟩
      rw [hk2]
      exact hLower τ ht
    have hh := cosh_mul_le_of_second_derivative_lower hQ hab (hd a hau) hDeriv
    have he' : k*(b-a) = R*(1/(m : ℝ))*waveLowerBlockRate m i L w V := by
      rw [hwidth]
      dsimp [k]
      ring
    rw [← he']
    apply le_trans _ hh
    have heC : (1/2)*Real.exp (k*(b-a)) ≤ Real.cosh (k*(b-a)) := by
      rw [Real.cosh_eq]
      linarith [Real.exp_pos (-(k*(b-a)))]
    simpa only [mul_comm (Q a)] using mul_le_mul_of_nonneg_right heC hQa
  · have hrate : waveLowerBlockRate m i L w V=0 := by
      change Real.sqrt (max lam 0)=0
      rw [max_eq_right (le_of_not_gt hpos),Real.sqrt_zero]
    rw [hrate,mul_zero,Real.exp_zero,mul_one]
    exact (by nlinarith [hQa] : (1/2)*Q a ≤ Q a).trans (hmono hau hbu hab)

private theorem tendsto_ratio_of_common_zero {f g : ℝ → ℝ} {a df dg : ℝ}
    (hf : HasDerivAt f df a) (hg : HasDerivAt g dg a)
    (hf0 : f a=0) (hg0 : g a=0) (h : dg ≠ 0) :
    Tendsto (fun x => f x/g x) (𝓝[≠] a) (𝓝 (df/dg)) := by
  apply (hf.tendsto_slope.div hg.tendsto_slope h).congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hxa : x ≠ a := hx
  change slope f a x/slope g a x=f x/g x
  rw [slope_def_field,slope_def_field,hf0,hg0,sub_zero,sub_zero,
    div_div_div_cancel_right₀ (sub_ne_zero.mpr hxa)]

/-- Two positive Dirichlet eigenfunctions on the same interval admit
a positive uniform pointwise transfer constant. The constant depends
only on the eigenfunctions and interval. -/
theorem WaveDirichletEigenfunction.exists_transfer {L : ℝ} (hL : 0 < L) {W Z : ℝ → ℝ}
    (ψ : WaveDirichletEigenfunction L W) (φ : WaveDirichletEigenfunction L Z) :
    ∃ c > (0 : ℝ), ∀ x ∈ Ioo (-L) L, c*ψ.value x ≤ φ.value x := by
  let a := -L
  let b := L
  let f := φ.value
  let g := ψ.value
  let r (x : ℝ) := if x=a then deriv f a/deriv g a else
    if x=b then deriv f b/deriv g b else f x/g x
  have hab : a < b := by dsimp [a,b]; linarith
  have hfd := φ.contDiff_value.differentiable (by norm_num)
  have hgd := ψ.contDiff_value.differentiable (by norm_num)
  have hc : ContinuousOn r (Icc a b) := by
    intro x hx
    rcases hx.1.eq_or_lt with h | h
    · subst x
      rw [← continuousWithinAt_sdiff_self]
      have ht := (tendsto_ratio_of_common_zero (hfd a).hasDerivAt (hgd a).hasDerivAt
        φ.left_zero ψ.left_zero ψ.left_deriv_pos.ne').mono_left
        (nhdsWithin_mono a (show Icc a b\{a} ⊆ {a}ᶜ from fun _ h => h.2))
      change Tendsto r (𝓝[Icc a b\{a}] a) (𝓝 (r a))
      rw [show r a = deriv f a/deriv g a by simp [r]]
      apply ht.congr'
      filter_upwards [self_mem_nhdsWithin,
        (nhdsWithin_le_nhds (s := Icc a b\{a})) (Iio_mem_nhds hab)] with y hy hyb
      have hya : y ≠ a := hy.2
      simp [r,f,g,hya,ne_of_lt hyb]
    · rcases hx.2.eq_or_lt with h' | h'
      · subst x
        rw [← continuousWithinAt_sdiff_self]
        have ht := (tendsto_ratio_of_common_zero (hfd b).hasDerivAt (hgd b).hasDerivAt
          φ.right_zero ψ.right_zero ψ.right_deriv_neg.ne).mono_left
          (nhdsWithin_mono b (show Icc a b\{b} ⊆ {b}ᶜ from fun _ h => h.2))
        change Tendsto r (𝓝[Icc a b\{b}] b) (𝓝 (r b))
        rw [show r b = deriv f b/deriv g b by simp [r,hab.ne.symm]]
        apply ht.congr'
        filter_upwards [self_mem_nhdsWithin,
          (nhdsWithin_le_nhds (s := Icc a b\{b})) (Ioi_mem_nhds hab)] with y hy hya
        have hyb : y ≠ b := hy.2
        simp [r,f,g,ne_of_gt hya,hyb]
      · have hc : ContinuousAt (fun y => f y/g y) x :=
          φ.contDiff_value.continuous.continuousAt.div ψ.contDiff_value.continuous.continuousAt
            (ψ.positive x ⟨h,h'⟩).ne'
        apply (hc.congr ?_).continuousWithinAt
        filter_upwards [Ioo_mem_nhds h h'] with y hy
        simp [r,ne_of_gt hy.1,ne_of_lt hy.2]
  have hr : ∀ x ∈ Icc a b, 0 < r x := by
    intro x hx
    rcases hx.1.eq_or_lt with h | h
    · subst x
      simp only [r,ite_eq_left rfl]
      exact div_pos φ.left_deriv_pos ψ.left_deriv_pos
    · rcases hx.2.eq_or_lt with h' | h'
      · subst x
        simp only [r,ite_eq_right hab.ne.symm]
        exact div_pos_of_neg_of_neg φ.right_deriv_neg ψ.right_deriv_neg
      · simp only [r,ite_eq_right (ne_of_gt h),ite_eq_right (ne_of_lt h')]
        exact div_pos (φ.positive x ⟨h,h'⟩) (ψ.positive x ⟨h,h'⟩)
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨a,le_rfl,hab.le⟩ hc
  refine ⟨r x,hr x hx,fun y hy => ?_⟩
  have hh : r x ≤ r y := hmin (Ioo_subset_Icc_self hy)
  have he : r y = φ.value y/ψ.value y := by
    have hya : y ≠ a := ne_of_gt hy.1
    have hyb : y ≠ b := ne_of_lt hy.2
    simp [r,f,g,hya,hyb]
  rw [he] at hh
  exact (le_div_iff₀ (ψ.positive y hy)).1 hh

/-- Transfer at the common time uses the physical projections
formed with the same wave solution. -/
theorem waveIntervalProjection_transfer {L R B c : ℝ} {w : ℝ → ℝ}
    {V : UnitTime → ℝ → ℝ} (hV : WavePotentialHypA B w V) (hR : 0 < R)
    {W Z : ℝ → ℝ} (ψ : WaveDirichletEigenfunction L W) (φ : WaveDirichletEigenfunction L Z)
    (h : ∀ x ∈ Ioo (-L) L, c*ψ.value x ≤ φ.value x) (t : UnitTime) :
    c*waveIntervalProjection R V L ψ.value t ≤ waveIntervalProjection R V L φ.value t := by
  have hU : Continuous (deterministicWaveEndpoint R V t) :=
    (hV.endpoint_continuous hR).comp (continuous_const.prodMk continuous_id)
  have hi {f : ℝ → ℝ} (hf : Continuous f) : Integrable f (waveIntervalMeasure L) :=
    (hf.continuousOn.integrableOn_compact (μ := volume)
      (isCompact_Icc (a := -L) (b := L))).mono_set Ioo_subset_Icc_self
  unfold waveIntervalProjection
  rw [← integral_const_mul]
  refine integral_mono_ae ((hi (hU.mul ψ.contDiff_value.continuous)).const_mul c)
    (hi (hU.mul φ.contDiff_value.continuous)) ?_
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo (-L) L) measurableSet_Ioo] with x hx
  have hh := mul_le_mul_of_nonneg_left (h x hx) (hV.endpoint_pos hR t x).le
  change c*(deterministicWaveEndpoint R V t x*ψ.value x) ≤
    deterministicWaveEndpoint R V t x*φ.value x
  linarith only [hh]

/-- The active blocks omit the final block of the partition. -/
def waveLowerBlockIndex (m : ℕ) (i : Fin (m-1)) : Fin m :=
  i.castLE (Nat.sub_le m 1)

/-- At m=n+2, choose the n+1 integral-one eigenfunctions and all n
positive interface constants before any wave speed is specified. -/
theorem waveLowerBlock_transferFamily (n : ℕ) {B L : ℝ} (hL : 0 < L)
    {w : ℝ → ℝ} {V : UnitTime → ℝ → ℝ} (hV : WavePotentialHypA B w V) :
    ∃ ψ : ∀ i : Fin (n+1), WaveDirichletEigenfunction L (V (waveBlockStart (n+2) i.castSucc)),
      (∀ i, (∫ x, (ψ i).value x ∂waveIntervalMeasure L)=1) ∧
      ∃ c : Fin n → ℝ, (∀ i, 0 < c i) ∧
        ∀ i x, x ∈ Ioo (-L) L → c i*(ψ i.castSucc).value x ≤ (ψ i.succ).value x := by
  choose ψ hψ using fun i : Fin (n+1) =>
    waveLowerBlockLambda_integralOneEigenfunction hL hV (n+2) i.castSucc
  choose c hc hTransfer using fun i : Fin n => (ψ i.castSucc).exists_transfer hL (ψ i.succ)
  exact ⟨ψ,hψ,c,hc,hTransfer⟩

/-- When the final cone covers the spatial interval, the integral-one
projection is at most the endpoint value at time one. -/
theorem waveIntervalProjection_le_final_endpoint {B R L : ℝ} {w : ℝ → ℝ}
    {V : UnitTime → ℝ → ℝ} (hV : WavePotentialHypA B w V) (hR : 0 < R)
    {W : ℝ → ℝ} (ψ : WaveDirichletEigenfunction L W)
    (hMass : (∫ x, ψ.value x ∂waveIntervalMeasure L)=1)
    (t : UnitTime) (hcone : L ≤ R*(1-t.val)) :
    waveIntervalProjection R V L ψ.value t ≤
      deterministicWaveEndpoint R V (⟨1,by simp⟩ : UnitTime) 0 := by
  let e : UnitTime := ⟨1,by simp⟩
  have hC : Continuous (deterministicWaveEndpoint R V t) :=
    (hV.endpoint_continuous hR).comp (continuous_const.prodMk continuous_id)
  have hi {f : ℝ → ℝ} (hf : Continuous f) : Integrable f (waveIntervalMeasure L) :=
    (hf.continuousOn.integrableOn_compact (μ := volume)
      (isCompact_Icc (a := -L) (b := L))).mono_set Ioo_subset_Icc_self
  have hI : Integrable (fun x => deterministicWaveEndpoint R V t x*ψ.value x)
      (waveIntervalMeasure L) := hi (hC.mul ψ.contDiff_value.continuous)
  have hψ := hi ψ.contDiff_value.continuous
  have hb : waveIntervalProjection R V L ψ.value t ≤
      ∫ x, deterministicWaveEndpoint R V e 0*ψ.value x ∂waveIntervalMeasure L := by
    apply integral_mono_ae hI (hψ.const_mul _)
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo (-L) L) measurableSet_Ioo] with x hx
    have hdist : |(0 : ℝ)-x| ≤ R*(1-t.val) := by
      rw [zero_sub,abs_neg]
      exact (abs_le.mpr ⟨hx.1.le,hx.2.le⟩).trans hcone
    exact mul_le_mul_of_nonneg_right
      (hV.endpoint_cone_le hR (s := t) (t := e) t.property.2 hdist) (ψ.positive x hx).le
  rw [integral_const_mul,hMass,mul_one] at hb
  exact hb

private theorem waveProjection_chain_lower {n : ℕ}
    {A G : Fin (n+1) → ℝ} {c : Fin n → ℝ}
    (hc : ∀ i, 0 ≤ c i)
    (h : ∀ i : Fin n, c i*((1/2)*Real.exp (G i.castSucc))*A i.castSucc ≤ A i.succ) :
    (1/2 : ℝ)^n*(∏ i : Fin n, c i)*Real.exp (∑ i : Fin n, G i.castSucc)*A 0 ≤ A (Fin.last n) := by
  induction n with
  | zero =>
    simp [show Fin.last 0 = 0 by rfl]
  | succ n ih =>
    let A' (i : Fin (n+1)) := A i.castSucc
    let G' (i : Fin (n+1)) := G i.castSucc
    let c' (i : Fin n) := c i.castSucc
    have h' (i : Fin n) : c' i*((1/2)*Real.exp (G' i.castSucc))*A' i.castSucc ≤ A' i.succ :=
      h i.castSucc
    have hprev := ih (A := A') (G := G') (c := c') (fun i => hc i.castSucc) h'
    have hstep := h (Fin.last n)
    change c (Fin.last n)*((1/2)*Real.exp (G (Fin.last n).castSucc))*A' (Fin.last n) ≤
      A (Fin.last (n+1)) at hstep
    have hcoef : 0 ≤ c (Fin.last n)*((1/2)*Real.exp (G (Fin.last n).castSucc)) :=
      mul_nonneg (hc _) (by positivity)
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left hprev hcoef).trans hstep)
    apply le_of_eq
    rw [Fin.prod_univ_castSucc,Fin.sum_univ_castSucc,Real.exp_add,pow_succ]
    change (1/2 : ℝ)^n*(1/2)*((∏ i : Fin n, c' i)*c (Fin.last n))*
        (Real.exp (∑ i : Fin n, G' i.castSucc)*Real.exp (G (Fin.last n).castSucc))*A' 0 = _
    ring

/-- The fixed-partition lower bound. The final block is reserved for
the cone comparison and contributes no spectral rate to the sum. -/
theorem waveEndpoint_lower_of_partition {B L : ℝ} (hL : 0 < L)
    {m : ℕ} (hm : 2 ≤ m) {w : ℝ → ℝ} {V : UnitTime → ℝ → ℝ}
    (hw : WaveTimeModulus w) (hV : WavePotentialHypA B w V) :
    ∃ C > (0 : ℝ), ∀ R ≥ L/(1/(m : ℝ)),
      C*Real.exp (R*(1/(m : ℝ))*
          ∑ i : Fin (m-1), waveLowerBlockRate m (waveLowerBlockIndex m i) L w V) ≤
        deterministicWaveEndpoint R V (⟨1,by simp⟩ : UnitTime) 0 := by
  cases m with
  | zero => omega
  | succ m =>
    cases m with
    | zero => omega
    | succ n =>
      obtain ⟨ψ,hψ,c,hc,htr⟩ := waveLowerBlock_transferFamily n hL hV
      let m := n+2
      let d := (1/2 : ℝ)^(n+1)*(∏ i : Fin n, c i)
      have hd : 0 < d := mul_pos (pow_pos (by norm_num) _) (Finset.prod_pos fun i _ => hc i)
      refine ⟨d,hd,?_⟩
      intro R hRmin
      have hm0 : 0 < m := by dsimp [m]; omega
      have hmR : 0 < (m : ℝ) := by exact_mod_cast hm0
      have hh : 0 < 1/(m : ℝ) := by positivity
      have hR : 0 < R := (div_pos hL hh).trans_le hRmin
      have hB : 0 ≤ B := (hV.nonneg ⟨0,by simp⟩ 0).trans (hV.bounded ⟨0,by simp⟩ 0)
      let A (i : Fin (n+1)) :=
        waveIntervalProjection R V L (ψ i).value (waveBlockStart m i.castSucc)
      let G (i : Fin (n+1)) :=
        R*(1/(m : ℝ))*waveLowerBlockRate m i.castSucc L w V
      have hStep (i : Fin n) : c i*((1/2)*Real.exp (G i.castSucc))*A i.castSucc ≤ A i.succ := by
        have hg := waveLowerBlockProjection_growth hL hm0 hw hV hR hB i.castSucc.castSucc
          (ψ i.castSucc) (hψ i.castSucc)
        have hEnd : waveBlockEnd m i.castSucc.castSucc = waveBlockStart m i.succ.castSucc :=
          Subtype.ext rfl
        have ht := waveIntervalProjection_transfer hV hR (ψ i.castSucc) (ψ i.succ)
          (htr i) (waveBlockStart m i.succ.castSucc)
        rw [hEnd] at hg
        rw [mul_assoc]
        exact (mul_le_mul_of_nonneg_left hg (hc i).le).trans ht
      have hchain := waveProjection_chain_lower (A := A) (G := G) (c := c)
        (fun i => (hc i).le) hStep
      let j : Fin (n+1) := Fin.last n
      have hg := waveLowerBlockProjection_growth hL hm0 hw hV hR hB j.castSucc (ψ j) (hψ j)
      have hEnd : (waveBlockEnd m j.castSucc).val = 1-1/(m : ℝ) := by
        change (((n+1 : ℕ) : ℝ)/(m : ℝ))=_
        push_cast
        dsimp [m]
        field_simp
        push_cast
        ring
      have hCover : L ≤ R*(1-(waveBlockEnd m j.castSucc).val) := by
        rw [hEnd,sub_sub_cancel]
        exact (div_le_iff₀ hh).1 hRmin
      have hlast := waveIntervalProjection_le_final_endpoint hV hR (ψ j) (hψ j)
        (waveBlockEnd m j.castSucc) hCover
      have hA0 : A 0=1 := by
        have ht : waveBlockStart m (0 : Fin (n+1)).castSucc = (⟨0,by simp⟩ : UnitTime) := by
          apply Subtype.ext
          change ((↑((0 : Fin (n+1)).castSucc).val : ℝ)/(m : ℝ)) = 0
          simp
        have he : A 0 = waveIntervalProjection R V L (ψ 0).value (⟨0,by simp⟩ : UnitTime) :=
          congrArg (fun s : UnitTime => waveIntervalProjection R V L (ψ 0).value s) ht
        rw [he,waveIntervalProjection_at_zero hV hR hB,hψ 0]
      have hSum : (∑ i : Fin (n+1), G i) =
          R*(1/(m : ℝ))*∑ i : Fin (n+1), waveLowerBlockRate m (waveLowerBlockIndex m i) L w V := by
        simp only [G,Finset.mul_sum]
        rfl
      have hAll : d*Real.exp (∑ i : Fin (n+1), G i) ≤
          deterministicWaveEndpoint R V (⟨1,by simp⟩ : UnitTime) 0 := by
        have hEndChain := mul_le_mul_of_nonneg_left hchain
          (show 0 ≤ (1/2)*Real.exp (G j) by positivity)
        refine le_trans ?_ (hEndChain.trans (hg.trans hlast))
        rw [hA0,Fin.sum_univ_castSucc,Real.exp_add]
        dsimp [d,j]
        rw [pow_succ]
        apply le_of_eq
        ring
      rw [hSum] at hAll
      exact hAll

end SWEColored
