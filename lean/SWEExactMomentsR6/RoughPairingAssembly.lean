module

public import SWEExactMomentsR6.ChainDeletion
public import SWEExactMomentsR6.IntegratedPairing
public import SWEExactMomentsR6.MomentGammaBound
public import SWEExactMomentsR6.OrderedTimeGamma
public import SWEExactMomentsR6.PairingSubadditivity
public import SWEExactMomentsR6.RieszSpatialComparison
import Mathlib.Tactic

@[expose] public section
set_option autoImplicit false

open MeasureTheory Set SWER6Amplitude
open scoped ENNReal

namespace SWEColored

private abbrev TupleReal (n : ℕ) := Fin n → ℝ
private abbrev RealPair := ℝ × ℝ
private abbrev PointChain (n : ℕ) := Fin n → RealPair

private def zipChain {n : ℕ} (p : TupleReal n × TupleReal n) : PointChain n :=
  fun i => (p.1 i, p.2 i)

private theorem measurable_zipChain {n : ℕ} :
    Measurable (zipChain (n := n)) :=
  measurable_pi_iff.2 fun i => ((measurable_pi_apply i).comp measurable_fst).prodMk
    ((measurable_pi_apply i).comp measurable_snd)

private theorem measurePreserving_zipChain (S : Set ℝ) (n : ℕ) :
    MeasurePreserving (zipChain (n := n))
      ((Measure.pi fun _ : Fin n => volume.restrict S).prod (volume : Measure (TupleReal n)))
      (orderedChainMeasure S n) :=
  (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
    (fun _ => volume.restrict S) (fun _ => volume)).symm
      (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n))

private theorem measurePreserving_interleave {A B C D : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (μa : Measure A) (μb : Measure B) (μc : Measure C) (μd : Measure D)
    [SFinite μa] [SFinite μb] [SFinite μc] [SFinite μd] :
    MeasurePreserving (fun p : (A × B) × (C × D) => ((p.1.1,p.2.1),(p.1.2,p.2.2)))
      ((μa.prod μb).prod (μc.prod μd)) ((μa.prod μc).prod (μb.prod μd)) := by
  have h₁ := measurePreserving_prodAssoc μa μb (μc.prod μd)
  have h₂ := MeasurePreserving.id μa |>.prod
    ((measurePreserving_prodAssoc μb μc μd).symm MeasurableEquiv.prodAssoc)
  have h₃ := MeasurePreserving.id μa |>.prod
    ((Measure.measurePreserving_swap (μ := μb) (ν := μc)).prod (MeasurePreserving.id μd))
  have h₄ := MeasurePreserving.id μa |>.prod (measurePreserving_prodAssoc μc μb μd)
  have h₅ := (measurePreserving_prodAssoc μa μc (μb.prod μd)).symm MeasurableEquiv.prodAssoc
  exact h₅.comp (h₄.comp (h₃.comp (h₂.comp h₁)))

private def fullChainInUnitBox {n : ℕ} : Set (PointChain n) :=
  univ.pi fun _ => Icc (0 : ℝ) 1 ×ˢ univ

private theorem measurableSet_fullChainInUnitBox (n : ℕ) :
    MeasurableSet (fullChainInUnitBox (n := n)) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Icc.prod MeasurableSet.univ

private theorem diagChain_eq_zero_outside_box {n : ℕ} (R : ℝ)
    (p : PointChain n) (hp : p ∉ fullChainInUnitBox) :
    diagonalChainKernel R p = 0 := by
  unfold diagonalChainKernel
  apply Finset.sum_eq_zero
  intro σ _
  by_contra hσ
  apply hp
  apply Set.mem_univ_pi.mpr
  intro j
  have h := orderedWaveKernel_endpoint_mem_Icc (fun i => p (σ i)) hσ (σ.symm j)
  exact ⟨by simpa only [Equiv.apply_symm_apply] using h, mem_univ _⟩

private theorem orderedChainMeasure_restrict_unitBox (n : ℕ) :
    (orderedChainMeasure (Ici 0) n).restrict fullChainInUnitBox =
      orderedChainMeasure (Icc 0 1) n := by
  unfold fullChainInUnitBox orderedChainMeasure
  rw [Measure.restrict_pi_pi]
  congr 1
  funext i
  rw [← Measure.prod_restrict, Measure.restrict_univ, Measure.restrict_restrict measurableSet_Icc,
    Set.inter_eq_left.mpr (show Icc (0 : ℝ) 1 ⊆ Ici 0 from fun _ h => h.1)]

private theorem diagonalPairingCoefficient_restrict_unitBox (n : ℕ) (R : ℝ)
    (ρ : RealPair → ℝ≥0∞) :
    diagonalPairingCoefficient n R ρ =
      ∫⁻ p, diagonalPairingIntegrand R ρ p ∂
        (orderedChainMeasure (Icc 0 1) n).prod (orderedChainMeasure (Icc 0 1) n) := by
  have : SigmaFinite (orderedChainMeasure (Ici 0) n) := by unfold orderedChainMeasure; infer_instance
  rw [diagonalPairingCoefficient, ← orderedChainMeasure_restrict_unitBox,
    Measure.prod_restrict, ← lintegral_indicator
      ((measurableSet_fullChainInUnitBox n).prod (measurableSet_fullChainInUnitBox n))]
  apply lintegral_congr
  intro p
  by_cases hp : p ∈ (fullChainInUnitBox (n := n)) ×ˢ fullChainInUnitBox
  · rw [indicator_of_mem hp]
  · rw [indicator_of_notMem hp]
    simp only [mem_prod, not_and_or] at hp
    rcases hp with h | h
    · simp [diagonalPairingIntegrand, diagChain_eq_zero_outside_box R _ h]
    · simp [diagonalPairingIntegrand, diagChain_eq_zero_outside_box R _ h]

private noncomputable def diagSpatialSlice {n : ℕ} (R : ℝ)
    (p : TupleReal n × TupleReal n) : ℝ≥0∞ :=
  ENNReal.ofReal (diagonalChainKernel R (zipChain p))

private theorem measurable_diagSpatialSlice (n : ℕ) (R : ℝ) :
    Measurable (diagSpatialSlice (n := n) R) :=
  ((measurable_diagonalChainKernel n R).comp measurable_zipChain).ennreal_ofReal

private theorem measurable_roughRieszCovariance (a b : ℝ) :
    Measurable (roughRieszCovariance a b) :=
  ((measurable_roughRieszFactor b).comp measurable_fst).mul
    ((measurable_roughRieszFactor a).comp measurable_snd)

private theorem diagonalPairingCoefficient_rough_le_time (n : ℕ) (R : ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ∈ Ico (0 : ℝ) 1) :
    diagonalPairingCoefficient n R (roughRieszCovariance a b) ≤
      ENNReal.ofReal (2/(1-b)+1)^n *
        ∫⁻ t, spatialRieszPairing a (fun x => diagSpatialSlice R (t,x))
          (fun x => diagSpatialSlice R (t,x)) ∂roughTimeMeasure n := by
  let μ := roughTimeMeasure n
  let ν : Measure (TupleReal n) := volume
  have : SigmaFinite μ := by dsimp [μ, roughTimeMeasure]; infer_instance
  let F := diagSpatialSlice (n := n) R
  let K := diagonalPairingIntegrand (n := n) R (roughRieszCovariance a b)
  have hK : Measurable K :=
    measurable_diagonalPairingIntegrand n R _ (measurable_roughRieszCovariance a b)
  have hmeasure : MeasurePreserving
      (fun p : (TupleReal n × TupleReal n) × (TupleReal n × TupleReal n) =>
        (zipChain (p.1.1,p.2.1),zipChain (p.1.2,p.2.2)))
      ((μ.prod μ).prod (ν.prod ν)) ((orderedChainMeasure (Icc 0 1) n).prod
        (orderedChainMeasure (Icc 0 1) n)) :=
    ((measurePreserving_zipChain (Icc 0 1) n).prod
      (measurePreserving_zipChain (Icc 0 1) n)).comp
      (measurePreserving_interleave μ μ ν ν)
  rw [diagonalPairingCoefficient_restrict_unitBox]
  change (∫⁻ p, K p ∂(orderedChainMeasure (Icc 0 1) n).prod (orderedChainMeasure (Icc 0 1) n)) ≤ _
  rw [← hmeasure.lintegral_comp hK]
  have hcomp : Measurable (fun p : (TupleReal n × TupleReal n) × (TupleReal n × TupleReal n) =>
      K (zipChain (p.1.1,p.2.1),zipChain (p.1.2,p.2.2))) := hK.comp hmeasure.measurable
  rw [lintegral_prod _ hcomp.aemeasurable]
  refine _root_.le_trans ?_ (lintegral_spatialRieszPairing_time_le ha hb (measurable_diagSpatialSlice n R))
  apply lintegral_mono
  intro p
  apply le_of_eq
  change (∫⁻ q, K (zipChain (p.1,q.1),zipChain (p.2,q.2)) ∂ν.prod ν) =
    spatialRieszPairing a (fun x => F (p.1,x)) (fun x => F (p.2,x)) * roughTimeWeight b p.1 p.2
  have hF : Measurable F := measurable_diagSpatialSlice n R
  have hx (t : TupleReal n) : Measurable (fun x => F (t,x)) :=
    hF.comp (measurable_const.prodMk measurable_id)
  have hf : Measurable (fun q : TupleReal n × TupleReal n =>
      F (p.1,q.1) * F (p.2,q.2) * ∏ i, roughRieszFactor a (q.1 i-q.2 i)) := by
    apply (((hx p.1).comp measurable_fst).mul ((hx p.2).comp measurable_snd)).mul
    apply Finset.measurable_prod
    intro i _
    exact (measurable_roughRieszFactor a).comp
      (((measurable_pi_apply i).comp measurable_fst).sub ((measurable_pi_apply i).comp measurable_snd))
  rw [spatialRieszPairing, ← lintegral_mul_const _ hf]
  apply lintegral_congr
  intro q
  simp only [K, F, diagonalPairingIntegrand, roughRieszCovariance, roughTimeWeight,
    diagSpatialSlice, zipChain, Finset.prod_mul_distrib]
  ac_rfl

private noncomputable def orderedSpatialSlice {n : ℕ} (R : ℝ) (σ : Equiv.Perm (Fin n))
    (p : TupleReal n × TupleReal n) : ℝ≥0∞ :=
  ENNReal.ofReal (orderedWaveKernel R (zipChain p ∘ σ) (1,0))

private theorem measurable_orderedSpatialSlice {n : ℕ} (R : ℝ) (σ : Equiv.Perm (Fin n)) :
    Measurable (orderedSpatialSlice R σ) := by
  have hm : Measurable (fun p : PointChain n => p ∘ σ) :=
    measurable_pi_iff.2 fun j => measurable_pi_apply (σ j)
  exact ((measurable_orderedWaveKernel n R).comp
    ((hm.comp measurable_zipChain).prodMk measurable_const)).ennreal_ofReal

private theorem diagSpatialSlice_eq_sum {n : ℕ} {R : ℝ} (hR : 0 < R)
    (p : TupleReal n × TupleReal n) :
    diagSpatialSlice R p = ∑ σ : Equiv.Perm (Fin n), orderedSpatialSlice R σ p := by
  unfold diagSpatialSlice diagonalChainKernel orderedSpatialSlice
  rw [ENNReal.ofReal_sum_of_nonneg (fun σ _ => orderedWaveKernel_nonneg hR _ _)]
  rfl

private theorem orderedSpatialSlice_eq_zero_of_ne {n : ℕ} {R : ℝ} (hR : 0 < R)
    {σ τ : Equiv.Perm (Fin n)} {t x y : TupleReal n}
    (hσ : orderedSpatialSlice R σ (t,x) ≠ 0) (h : τ ≠ σ) :
    orderedSpatialSlice R τ (t,y) = 0 := by
  have hn₁ : orderedWaveKernel R (zipChain (t,x) ∘ σ) (1,0) ≠ 0 := by
    intro hz
    simp [orderedSpatialSlice, hz] at hσ
  by_contra hτ
  have hn₂ : orderedWaveKernel R (zipChain (t,y) ∘ τ) (1,0) ≠ 0 := by
    intro hz
    simp [orderedSpatialSlice, hz] at hτ
  exact h (orderedWaveKernel_perm_eq_of_common_times hR (p := zipChain (t,y))
    (q := zipChain (t,x)) (fun _ => rfl) hn₂ hn₁)

private theorem diagSpatialSlice_mul_eq_sum {n : ℕ} {R : ℝ} (hR : 0 < R)
    (t x y : TupleReal n) :
    diagSpatialSlice R (t,x) * diagSpatialSlice R (t,y) =
      ∑ σ : Equiv.Perm (Fin n), orderedSpatialSlice R σ (t,x) * orderedSpatialSlice R σ (t,y) := by
  classical
  rw [diagSpatialSlice_eq_sum hR, diagSpatialSlice_eq_sum hR, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases hσ : orderedSpatialSlice R σ (t,x) = 0
  · simp [hσ]
  rw [Finset.mul_sum]
  apply Finset.sum_eq_single σ
  · intro τ _ hτ
    rw [orderedSpatialSlice_eq_zero_of_ne hR hσ hτ, mul_zero]
  · simp

private noncomputable def spatialCovProduct {n : ℕ} (a : ℝ)
    (p : TupleReal n × TupleReal n) : ℝ≥0∞ :=
  ∏ i, roughRieszFactor a (p.1 i-p.2 i)

attribute [local irreducible] roughRieszFactor in
private theorem measurable_spatialCovProduct (n : ℕ) (a : ℝ) :
    Measurable (spatialCovProduct (n := n) a) := by
  unfold spatialCovProduct
  apply Finset.measurable_prod
  intro i _
  have h : Measurable (fun p : TupleReal n × TupleReal n => p.1 i-p.2 i) :=
    ((measurable_pi_apply i).comp measurable_fst).sub ((measurable_pi_apply i).comp measurable_snd)
  exact (measurable_roughRieszFactor a).comp h

private noncomputable def orderedSelfPairIntegrand {n : ℕ} (a R : ℝ)
    (σ : Equiv.Perm (Fin n)) (p : TupleReal n × (TupleReal n × TupleReal n)) : ℝ≥0∞ :=
  orderedSpatialSlice R σ (p.1,p.2.1) * orderedSpatialSlice R σ (p.1,p.2.2) *
    spatialCovProduct a p.2

private theorem measurable_orderedSelfPairIntegrand {n : ℕ} (a R : ℝ) (σ : Equiv.Perm (Fin n)) :
    Measurable (orderedSelfPairIntegrand a R σ) :=
  (((measurable_orderedSpatialSlice R σ).comp (measurable_fst.prodMk measurable_snd.fst)).mul
    ((measurable_orderedSpatialSlice R σ).comp (measurable_fst.prodMk measurable_snd.snd))).mul
    ((measurable_spatialCovProduct n a).comp measurable_snd)

private theorem measurePreserving_comp_perm {X : Type*} [MeasurableSpace X] {n : ℕ}
    (μ : Measure X) [SigmaFinite μ] (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun t : Fin n → X => t ∘ σ) (Measure.pi fun _ : Fin n => μ)
      (Measure.pi fun _ : Fin n => μ) := by
  have he : (fun t : Fin n → X => t ∘ σ) = MeasurableEquiv.piCongrLeft (fun _ : Fin n => X) σ.symm := by
    funext p j
    simpa only [Equiv.symm_apply_apply, Function.comp_apply] using
      (MeasurableEquiv.piCongrLeft_apply_apply σ.symm (β := fun _ : Fin n => X) p (σ j)).symm
  rw [he]
  exact measurePreserving_piCongrLeft (fun _ : Fin n => μ) σ.symm

private theorem orderedSelfPair_lintegral_perm {n : ℕ} (a R : ℝ)
    (σ : Equiv.Perm (Fin n)) :
    (∫⁻ p, orderedSelfPairIntegrand a R σ p ∂
      (roughTimeMeasure n).prod ((volume : Measure (TupleReal n)).prod volume)) =
    ∫⁻ p, orderedSelfPairIntegrand a R 1 p ∂
      (roughTimeMeasure n).prod ((volume : Measure (TupleReal n)).prod volume) := by
  let time := roughTimeMeasure n
  let space : Measure (TupleReal n) := volume
  let e (p : TupleReal n × (TupleReal n × TupleReal n)) :=
    (p.1 ∘ σ, p.2.1 ∘ σ, p.2.2 ∘ σ)
  have ht := measurePreserving_comp_perm (volume.restrict (Icc (0 : ℝ) 1)) σ
  have hx := measurePreserving_comp_perm (volume : Measure ℝ) σ
  have hm : MeasurePreserving e (time.prod (space.prod space)) (time.prod (space.prod space)) :=
    ht.prod (hx.prod hx)
  have he (p : TupleReal n × (TupleReal n × TupleReal n)) :
      orderedSelfPairIntegrand a R σ p = orderedSelfPairIntegrand a R 1 (e p) := by
    unfold orderedSelfPairIntegrand orderedSpatialSlice spatialCovProduct
    have hc (t x : TupleReal n) : zipChain (t,x) ∘ σ = zipChain (t ∘ σ,x ∘ σ) ∘ (1 : Equiv.Perm (Fin n)) := by
      funext i
      simp only [Function.comp_apply, Equiv.Perm.one_apply, zipChain]
    simp only [e, hc]
    congr 1
    exact (Fintype.prod_equiv σ
      (fun j => roughRieszFactor a (p.2.1 (σ j)-p.2.2 (σ j)))
      (fun j => roughRieszFactor a (p.2.1 j-p.2.2 j)) (fun _ => rfl)).symm
  simp_rw [he]
  exact hm.lintegral_comp (measurable_orderedSelfPairIntegrand a R 1)

private theorem diagSelf_lintegral_eq_factorial_mul {n : ℕ} {R : ℝ} (hR : 0 < R) (a : ℝ) :
    (∫⁻ t, spatialRieszPairing a (fun x => diagSpatialSlice R (t,x))
        (fun x => diagSpatialSlice R (t,x)) ∂roughTimeMeasure n) =
      (n.factorial : ℝ≥0∞) * ∫⁻ p, orderedSelfPairIntegrand a R 1 p ∂
        (roughTimeMeasure n).prod ((volume : Measure (TupleReal n)).prod volume) := by
  let K (p : TupleReal n × (TupleReal n × TupleReal n)) :=
    diagSpatialSlice R (p.1,p.2.1) * diagSpatialSlice R (p.1,p.2.2) * spatialCovProduct a p.2
  have hK : Measurable K :=
    (((measurable_diagSpatialSlice n R).comp (measurable_fst.prodMk measurable_snd.fst)).mul
      ((measurable_diagSpatialSlice n R).comp (measurable_fst.prodMk measurable_snd.snd))).mul
      ((measurable_spatialCovProduct n a).comp measurable_snd)
  change (∫⁻ t, ∫⁻ p, K (t,p) ∂(volume : Measure (TupleReal n)).prod volume ∂roughTimeMeasure n) = _
  rw [← lintegral_prod _ hK.aemeasurable]
  have he (p : TupleReal n × (TupleReal n × TupleReal n)) :
      K p = ∑ σ : Equiv.Perm (Fin n), orderedSelfPairIntegrand a R σ p := by
    unfold K orderedSelfPairIntegrand
    rw [diagSpatialSlice_mul_eq_sum hR, Finset.sum_mul]
  simp_rw [he]
  rw [lintegral_finsetSum _ (fun σ _ => measurable_orderedSelfPairIntegrand a R σ)]
  simp_rw [orderedSelfPair_lintegral_perm]
  simp [Fintype.card_perm, nsmul_eq_mul]

private theorem zipChain_snoc {n : ℕ} (t x : TupleReal n) (j : Fin (n+1)) :
    Fin.snoc (α := fun _ => RealPair) (zipChain (t,x)) (1,0) j =
      (Fin.snoc (α := fun _ => ℝ) t 1 j, Fin.snoc (α := fun _ => ℝ) x 0 j) := by
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [Fin.snoc_last]
  · simp only [Fin.snoc_castSucc, zipChain]

private theorem orderedSelfPair_time_le {n : ℕ} {a R : ℝ}
    (ha : a ∈ Ico (0 : ℝ) 1) (hR : 0 < R) (t : TupleReal n) :
    (∫⁻ p, orderedSelfPairIntegrand a R 1 (t,p) ∂(volume : Measure (TupleReal n)).prod volume) ≤
      ENNReal.ofReal (roughSpatialConstant a * R ^ (-a)) ^ n *
        orderedTimeGapWeight (3-a) t 1 := by
  classical
  let next := Fin.snoc (α := fun _ => ℝ) t 1
  let gap (i : Fin n) := next i.succ - t i
  let c := roughSpatialConstant a * R ^ (-a)
  have hcomp (x : TupleReal n) : zipChain (t,x) ∘ (1 : Equiv.Perm (Fin n)) = zipChain (t,x) := by
    funext i
    simp only [Function.comp_apply, Equiv.Perm.one_apply]
  by_cases ht : ∀ i : Fin n, 0 < t i ∧ t i < next i.succ
  · have hg (i : Fin n) : 0 < gap i := sub_pos.mpr (ht i).2
    have hw (x : TupleReal n) : orderedSpatialSlice R 1 (t,x) =
        ∏ i, ENNReal.ofReal (waveKernel R (gap i)
          (Fin.snoc (α := fun _ => ℝ) x 0 i.succ - x i)) := by
      rw [orderedSpatialSlice, hcomp]
      simp only [orderedWaveKernel, zipChain_snoc]
      have ho (i : Fin n) : 0 < (zipChain (t,x) i).1 ∧
          (zipChain (t,x) i).1 < (Fin.snoc (α := fun _ => ℝ) t 1 i.succ) := ht i
      rw [ite_eq_left ho, ENNReal.ofReal_prod_of_nonneg (fun i _ => waveKernel_nonneg hR _ _)]
      rfl
    have hm : MeasurePreserving (zipChain (n := n))
        ((volume : Measure (TupleReal n)).prod volume)
        (Measure.pi fun _ : Fin n => (volume : Measure ℝ).prod volume) := by
      simpa only [Measure.restrict_univ, orderedChainMeasure, ← MeasureTheory.volume_pi] using
        measurePreserving_zipChain (univ : Set ℝ) n
    have he : MeasurableEmbedding (zipChain (n := n)) :=
      (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)).symm.measurableEmbedding
    calc
      _ = ∫⁻ p, pairedConeChainWeight a R gap (zipChain p) (0,0) ∂
          (volume : Measure (TupleReal n)).prod volume := by
        apply lintegral_congr
        intro p
        unfold orderedSelfPairIntegrand spatialCovProduct pairedConeChainWeight pairedConeStep
        simp only [hw, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro i _
        have hzip (j : Fin (n+1)) :
            Fin.snoc (α := fun _ => RealPair) (zipChain p) (0,0) j =
              (Fin.snoc (α := fun _ => ℝ) p.1 0 j, Fin.snoc (α := fun _ => ℝ) p.2 0 j) := by
          refine Fin.lastCases ?_ (fun k => ?_) j
          · simp only [Fin.snoc_last]
          · simp only [Fin.snoc_castSucc, zipChain]
        rw [hzip]
        rfl
      _ ≤ ∏ i, ENNReal.ofReal (roughSpatialConstant a * R ^ (-a) * (gap i) ^ (2-a)) := by
        rw [hm.lintegral_comp_emb he (fun p => pairedConeChainWeight a R gap p (0,0))]
        exact lintegral_pairedConeChainWeight_le ha hR gap hg (0,0)
      _ = _ := by
        have hc : 0 ≤ c := mul_nonneg (roughSpatialConstant_pos ha.2).le (Real.rpow_nonneg hR.le _)
        have hstep (i : Fin n) :
            ENNReal.ofReal (roughSpatialConstant a * R ^ (-a) * (gap i) ^ (2-a)) =
              ENNReal.ofReal c * ENNReal.ofReal (gap i ^ (2-a)) :=
          ENNReal.ofReal_mul hc
        simp_rw [hstep]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        congr 1
        unfold orderedTimeGapWeight
        apply Finset.prod_congr rfl
        intro i _
        rw [ite_eq_left (ht i)]
        congr 2
        ring
  · have hz (x : TupleReal n) : orderedSpatialSlice R 1 (t,x) = 0 := by
      rw [orderedSpatialSlice, hcomp]
      simp only [orderedWaveKernel, zipChain_snoc]
      have hnot : ¬ ∀ i : Fin n, 0 < (zipChain (t,x) i).1 ∧
          (zipChain (t,x) i).1 < (Fin.snoc (α := fun _ => ℝ) t 1 i.succ) := ht
      rw [ite_eq_right hnot, ENNReal.ofReal_zero]
    simp [orderedSelfPairIntegrand, hz]

private theorem orderedSelfPair_lintegral_le_gamma {n : ℕ} {a R : ℝ}
    (ha : a ∈ Ico (0 : ℝ) 1) (hR : 0 < R) :
    (∫⁻ p, orderedSelfPairIntegrand a R 1 p ∂
      (roughTimeMeasure n).prod ((volume : Measure (TupleReal n)).prod volume)) ≤
      ENNReal.ofReal ((roughSpatialConstant a * R ^ (-a)) ^ n *
        (Real.Gamma (3-a))^n / Real.Gamma ((3-a)*(n : ℝ)+1)) := by
  let c := roughSpatialConstant a * R ^ (-a)
  have hc : 0 ≤ c := mul_nonneg (roughSpatialConstant_pos ha.2).le (Real.rpow_nonneg hR.le _)
  have hκ : 1 ≤ 3-a := by linarith [ha.2]
  have hm := measurable_orderedSelfPairIntegrand (n := n) a R 1
  rw [lintegral_prod _ hm.aemeasurable]
  calc
    _ ≤ ∫⁻ t, ENNReal.ofReal c ^ n * orderedTimeGapWeight (3-a) t 1 ∂roughTimeMeasure n :=
      lintegral_mono fun t => orderedSelfPair_time_le ha hR t
    _ = _ := by
      rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
      unfold roughTimeMeasure
      rw [orderedTimeGapWeight_lintegral hκ n zero_lt_one Ioo_subset_Icc_self,
        Real.one_rpow, mul_one, ← ENNReal.ofReal_pow hc, ← ENNReal.ofReal_mul (pow_nonneg hc _)]
      congr 1
      ring

/-- The product of the temporal row constant, spatial cone constant,
and ordered-time Gamma factor in the first inequality of (5.11). -/
noncomputable def roughMomentConstant (a b : ℝ) : ℝ :=
  (2/(1-b)+1) * roughSpatialConstant a * Real.Gamma (3-a)

theorem roughMomentConstant_pos {a b : ℝ}
    (ha : a ∈ Ico (0 : ℝ) 1) (hb : b ∈ Ico (0 : ℝ) 1) :
    0 < roughMomentConstant a b := by
  have hrow : 0 < 2/(1-b)+1 := by have := sub_pos.mpr hb.2; positivity
  exact mul_pos (mul_pos hrow (roughSpatialConstant_pos ha.2))
    (Real.Gamma_pos_of_pos (by linarith [ha.2]))

private theorem diagonalPairingCoefficient_const_mul (n : ℕ) (R c : ℝ) (ρ : RealPair → ℝ≥0∞) :
    diagonalPairingCoefficient n R (fun z => ENNReal.ofReal c * ρ z) =
      ENNReal.ofReal c ^ n * diagonalPairingCoefficient n R ρ := by
  unfold diagonalPairingCoefficient
  rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
  apply lintegral_congr
  intro p
  simp only [diagonalPairingIntegrand, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  ac_rfl

private theorem normalized_rough_coefficient_le (n : ℕ) {a b c R : ℝ}
    (ha : a ∈ Ico (0 : ℝ) 1) (hb : b ∈ Ico (0 : ℝ) 1) (hc : 0 < c) (hR : 0 < R) :
    ENNReal.ofReal (R ^ (3*n) / (n.factorial : ℝ)) *
      diagonalPairingCoefficient n R (fun z => ENNReal.ofReal c * roughRieszCovariance a b z) ≤
    ENNReal.ofReal ((c * roughMomentConstant a b * R ^ (3-a)) ^ n /
      Real.Gamma ((3-a)*(n : ℝ)+1)) := by
  let B := 2/(1-b)+1
  let G := Real.Gamma (3-a)
  let C := roughSpatialConstant a
  let H := Real.Gamma ((3-a)*(n : ℝ)+1)
  let W := (C * R ^ (-a))^n * G^n / H
  have hB : 0 ≤ B := by dsimp [B]; have := sub_pos.mpr hb.2; positivity
  have hC : 0 ≤ C := (roughSpatialConstant_pos ha.2).le
  have hG : 0 ≤ G := (Real.Gamma_pos_of_pos (by linarith [ha.2] : 0 < 3-a)).le
  have hH : 0 < H := by
    dsimp [H]
    apply Real.Gamma_pos_of_pos
    have : 0 < 3-a := by linarith [ha.2]
    positivity
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hh := diagonalPairingCoefficient_rough_le_time n R ha.1 hb
  rw [diagSelf_lintegral_eq_factorial_mul hR] at hh
  have hu : diagonalPairingCoefficient n R (roughRieszCovariance a b) ≤
      ENNReal.ofReal B^n * ((n.factorial : ℝ≥0∞) * ENNReal.ofReal W) :=
    hh.trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl (orderedSelfPair_lintegral_le_gamma ha hR)))
  rw [diagonalPairingCoefficient_const_mul]
  refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl hu)).trans_eq ?_
  calc
    _ = (ENNReal.ofReal (R ^ (3*n) / (n.factorial : ℝ)) * (n.factorial : ℝ≥0∞)) *
        (ENNReal.ofReal c^n * (ENNReal.ofReal B^n * ENNReal.ofReal W)) := by ac_rfl
    _ = _ := by
      have hfac : ENNReal.ofReal (R ^ (3*n) / (n.factorial : ℝ)) * (n.factorial : ℝ≥0∞) =
          ENNReal.ofReal (R ^ (3*n)) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
          div_mul_cancel₀ _ (by positivity)]
      rw [hfac, ← ENNReal.ofReal_pow hc.le, ← ENNReal.ofReal_pow hB,
        ← ENNReal.ofReal_mul (pow_nonneg hB _), ← ENNReal.ofReal_mul (pow_nonneg hc.le _),
        ← ENNReal.ofReal_mul (pow_nonneg hR.le _)]
      congr 1
      dsimp only [W]
      have hrpow : (R:ℝ)^3 * R ^ (-a) = R ^ (3-a) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hR, sub_eq_add_neg]
        norm_num
      have hr :
          R ^ (3*n) * (c^n * (B^n * ((C * R ^ (-a))^n * G^n))) =
            (c * roughMomentConstant a b * R ^ (3-a))^n := by
        rw [pow_mul, ← hrpow, ← mul_pow, ← mul_pow, ← mul_pow, ← mul_pow, roughMomentConstant]
        congr 1
        dsimp [B, C, G]
        ring
      simp only [div_eq_mul_inv]
      calc
        _ = (R ^ (3*n) * (c^n * (B^n * ((C * R ^ (-a))^n * G^n)))) * H⁻¹ := by ring
        _ = _ := by rw [hr]

private theorem momentGammaSeries_eq_one_add (a A c R : ℝ) :
    momentGammaSeries a A c R =
      1 + ∑' k : ℕ, ENNReal.ofReal (((c*A*R^(3-a))^(k+1)) /
        Real.Gamma ((3-a)*((k+1 : ℕ):ℝ)+1)) := by
  unfold momentGammaSeries
  rw [tsum_eq_zero_add' ENNReal.summable]
  simp

/-- The first inequality of (5.11) for the actual pairing series, with a
positive constant depending only on the two Riesz exponents. -/
theorem pairingMomentSeries_le_momentGammaSeries {a b c R : ℝ}
    (ha : a ∈ Ico (0 : ℝ) 1) (hb : b ∈ Ico (0 : ℝ) 1) (hc : 0 < c) (hR : 0 < R) :
    pairingMomentSeries R (fun z => ENNReal.ofReal c * roughRieszCovariance a b z) ≤
      momentGammaSeries a (roughMomentConstant a b) c R := by
  rw [momentGammaSeries_eq_one_add, pairingMomentSeries]
  exact add_le_add le_rfl (ENNReal.tsum_le_tsum
    (fun k => normalized_rough_coefficient_le (k+1) ha hb hc hR))

/-- Both inequalities of (5.11) with the original parameter dependence. -/
theorem roughMomentBound : RoughMomentBound := by
  refine ⟨roughMomentConstant, fun _ => 2 * Real.exp 1, fun _ => 2, ?_, ?_⟩
  · intro a ha
    exact ⟨by positivity, by norm_num⟩
  · intro a ha b hb
    refine ⟨roughMomentConstant_pos ha hb, fun c R hc hR => ⟨?_, ?_⟩⟩
    · exact pairingMomentSeries_le_momentGammaSeries ha hb hc hR
    · exact momentGammaSeries_le_exp ha (roughMomentConstant_pos ha hb) hc hR

/-- The real logarithmic cutoff split (5.13), with the series finiteness
supplied by the proved rough moment bound. -/
theorem cutoffLogSplit : CutoffLogSplit :=
  cutoffLogSplit_of_rough roughMomentBound

end SWEColored
