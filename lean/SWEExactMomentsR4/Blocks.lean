module
public import SWEExactMomentsR4.Energy
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic

set_option autoImplicit false
@[expose] public section
noncomputable section
open Finset Filter Set
open scoped Topology
namespace SWEExactMomentsR4.Blocks
variable {ι : Type*}

def blockProduct (s : Finset ι) (c delta mu : ι → ℝ) (L R : ℝ) : ℝ :=
  ∏ i ∈ s, c i * Real.cosh ((R * delta i - 2 * L) * mu i)

def blockRate (s : Finset ι) (delta mu : ι → ℝ) : ℝ := ∑ i ∈ s, delta i * mu i

def lowerPrefactor (s : Finset ι) (c mu : ι → ℝ) (L : ℝ) : ℝ :=
  (∏ i ∈ s, c i / 2) * Real.exp (-2 * L * ∑ i ∈ s, mu i)

def upperPrefactor (s : Finset ι) (c mu : ι → ℝ) (L : ℝ) : ℝ :=
  (∏ i ∈ s, c i) * Real.exp (-2 * L * ∑ i ∈ s, mu i)

/-- The fixed loss from the reserved time is retained in the prefactor. -/
theorem lowerPrefactor_pos (s : Finset ι) (c mu : ι → ℝ) (L : ℝ)
    (hc : ∀ i ∈ s, 0 < c i) : 0 < lowerPrefactor s c mu L := by
  exact mul_pos (Finset.prod_pos fun i hi => div_pos (hc i hi) (by norm_num)) (Real.exp_pos _)

theorem upperPrefactor_pos (s : Finset ι) (c mu : ι → ℝ) (L : ℝ)
    (hc : ∀ i ∈ s, 0 < c i) : 0 < upperPrefactor s c mu L := by
  exact mul_pos (Finset.prod_pos hc) (Real.exp_pos _)

private theorem exponential_product (s : Finset ι) (c delta mu : ι → ℝ) (L R : ℝ) :
    (∏ i ∈ s, c i * Real.exp ((R * delta i - 2 * L) * mu i)) =
    upperPrefactor s c mu L * Real.exp (R * blockRate s delta mu) := by
  rw [Finset.prod_mul_distrib, ← Real.exp_sum]
  have hs : (∑ i ∈ s, (R * delta i - 2 * L) * mu i) =
      -2 * L * (∑ i ∈ s, mu i) + R * (∑ i ∈ s, delta i * mu i) := by
    simp_rw [sub_mul, mul_assoc]
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  rw [hs, Real.exp_add]
  dsimp [upperPrefactor, blockRate]
  ring

/-- Genuine finite product estimate; no exponential endpoint bound is assumed. -/
theorem blockProduct_lower (s : Finset ι) (c delta mu : ι → ℝ) (L R : ℝ)
    (hc : ∀ i ∈ s, 0 < c i) :
    lowerPrefactor s c mu L * Real.exp (R * blockRate s delta mu) ≤
      blockProduct s c delta mu L R := by
  have hp : (∏ i ∈ s, (c i / 2) * Real.exp ((R * delta i - 2 * L) * mu i)) ≤
      blockProduct s c delta mu L R := by
    apply Finset.prod_le_prod₀
    · intro i hi
      exact mul_nonneg (div_nonneg (hc i hi).le (by norm_num)) (Real.exp_pos _).le
    · intro i hi
      have h : Real.exp ((R * delta i - 2 * L) * mu i) / 2 ≤
          Real.cosh ((R * delta i - 2 * L) * mu i) := by
        rw [Real.cosh_eq]
        linarith [Real.exp_pos (-((R * delta i - 2 * L) * mu i))]
      convert mul_le_mul_of_nonneg_left h (hc i hi).le using 1; ring
  rw [exponential_product] at hp
  exact hp

/-- One explicit threshold works for every reserved block interval. -/
theorem reservation_threshold (s : Finset ι) (delta : ι → ℝ) (L R : ℝ)
    (hL : 0 ≤ L) (hdelta : ∀ i ∈ s, 0 < delta i)
    (hR : (∑ i ∈ s, 2 * L / delta i) ≤ R) :
    ∀ i ∈ s, 2 * L ≤ R * delta i := by
  intro i hi
  have h : 2 * L / delta i ≤ R :=
    (Finset.single_le_sum (fun j hj => div_nonneg (mul_nonneg (by norm_num) hL)
      (hdelta j hj).le) hi).trans hR
  exact (div_le_iff₀ (hdelta i hi)).mp h

/-- On reserved blocks the matching upper product has a fixed prefactor too. -/
theorem blockProduct_upper (s : Finset ι) (c delta mu : ι → ℝ) (L R : ℝ)
    (hc : ∀ i ∈ s, 0 < c i) (hmu : ∀ i ∈ s, 0 ≤ mu i)
    (hfit : ∀ i ∈ s, 2 * L ≤ R * delta i) :
    blockProduct s c delta mu L R ≤
      upperPrefactor s c mu L * Real.exp (R * blockRate s delta mu) := by
  rw [← exponential_product]
  apply Finset.prod_le_prod₀
  · intro i hi
    exact mul_nonneg (hc i hi).le (Real.cosh_pos _).le
  · intro i hi
    apply mul_le_mul_of_nonneg_left _ (hc i hi).le
    have hx : 0 ≤ (R * delta i - 2 * L) * mu i := mul_nonneg (sub_nonneg.mpr (hfit i hi)) (hmu i hi)
    rw [Real.cosh_eq]
    have he := Real.exp_le_exp.mpr (show -((R * delta i - 2 * L) * mu i) ≤ (R * delta i - 2 * L) * mu i by linarith)
    linarith

/-- A fixed multiplicative constant contributes no normalized logarithmic rate. -/
theorem log_fixed_exponential_limit (C A : ℝ) (hC : 0 < C) :
    Tendsto (fun R : ℝ => Real.log (C * Real.exp (R*A)) / R) atTop (𝓝 A) := by
  have hc : Tendsto (fun R : ℝ => Real.log C / R) atTop (𝓝 0) :=
    tendsto_id.const_div_atTop _
  have ht : Tendsto (fun R : ℝ => Real.log C / R + A) atTop (𝓝 A) := by
    simpa using hc.add_const A
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  rw [Real.log_mul hC.ne' (Real.exp_ne_zero _), Real.log_exp]
  field_simp

/-- Exact logarithmic limit of the derived finite cosh product. -/
theorem blockProduct_log_limit (s : Finset ι) (c delta mu : ι → ℝ) (L : ℝ)
    (hc : ∀ i ∈ s, 0 < c i) (hdelta : ∀ i ∈ s, 0 < delta i)
    (hmu : ∀ i ∈ s, 0 ≤ mu i) (hL : 0 ≤ L) :
    Tendsto (fun R : ℝ => Real.log (blockProduct s c delta mu L R) / R)
      atTop (𝓝 (blockRate s delta mu)) := by
  have hlo := log_fixed_exponential_limit (lowerPrefactor s c mu L) (blockRate s delta mu)
    (lowerPrefactor_pos s c mu L hc)
  have hhi := log_fixed_exponential_limit (upperPrefactor s c mu L) (blockRate s delta mu)
    (upperPrefactor_pos s c mu L hc)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    apply div_le_div_of_nonneg_right _ hR.le
    exact Real.log_le_log (mul_pos (lowerPrefactor_pos s c mu L hc) (Real.exp_pos _))
      (blockProduct_lower s c delta mu L R hc)
  · filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (∑ i ∈ s, 2*L/delta i)] with R hR hfit
    apply div_le_div_of_nonneg_right _ hR.le
    have hp : 0 < blockProduct s c delta mu L R :=
      Finset.prod_pos fun i hi => mul_pos (hc i hi) (Real.cosh_pos _)
    exact Real.log_le_log hp (blockProduct_upper s c delta mu L R hc hmu
      (reservation_threshold s delta L R hL hdelta hfit))

/-- Propagate actual block amplitudes; the eigenfunction/averaging transfer
that supplies each one-step inequality is a separate analytic input. -/
theorem amplitude_product_lower (n : ℕ) (a q : ℕ → ℝ)
    (ha : ∀ i < n, 0 ≤ a i) (hstep : ∀ i < n, a i * q i ≤ q (i+1)) :
    q 0 * (∏ i ∈ Finset.range n, a i) ≤ q n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hi := ih (fun i h => ha i (by omega)) (fun i h => hstep i (by omega))
    calc
      _ = a n * (q 0 * ∏ i ∈ Finset.range n, a i) := by rw [Finset.prod_range_succ]; ring
      _ ≤ a n * q n := mul_le_mul_of_nonneg_left hi (ha n (by omega))
      _ ≤ q (n+1) := hstep n (by omega)

/-- Explicit endpoint lower estimate, assembled from the finite amplitude recurrence. -/
theorem amplitude_endpoint_lower (n : ℕ) (c delta mu q : ℕ → ℝ) (L R : ℝ)
    (hc : ∀ i < n, 0 < c i) (hq0 : 1 ≤ q 0)
    (hstep : ∀ i < n, c i * Real.cosh ((R*delta i-2*L)*mu i) * q i ≤ q (i+1)) :
    lowerPrefactor (Finset.range n) c mu L * Real.exp (R * blockRate (Finset.range n) delta mu) ≤ q n := by
  have ha (i : ℕ) (hi : i < n) : 0 ≤ c i * Real.cosh ((R*delta i-2*L)*mu i) :=
    mul_nonneg (hc i hi).le (Real.cosh_pos _).le
  have hp := amplitude_product_lower n (fun i => c i * Real.cosh ((R*delta i-2*L)*mu i)) q ha hstep
  have hprod : 0 ≤ blockProduct (Finset.range n) c delta mu L R :=
    Finset.prod_nonneg fun i hi => ha i (Finset.mem_range.mp hi)
  have hstart := mul_le_mul_of_nonneg_right hq0 hprod
  have hl := blockProduct_lower (Finset.range n) c delta mu L R (fun i hi => hc i (Finset.mem_range.mp hi))
  have hstart' : blockProduct (Finset.range n) c delta mu L R ≤
      q 0 * blockProduct (Finset.range n) c delta mu L R := by simpa only [one_mul] using hstart
  exact hl.trans (hstart'.trans hp)

/-- Finite jump propagation with the full product, not an assumed final exponent. -/
theorem jump_chain_upper (n : ℕ) (E J k : ℕ → ℝ)
    (hJ : ∀ i < n, 0 ≤ J i)
    (hstep : ∀ i < n, E (i+1) ≤ J i * Real.exp (k i) * E i) :
    E n ≤ E 0 * (∏ i ∈ Finset.range n, J i) * Real.exp (∑ i ∈ Finset.range n, k i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hi := ih (fun i h => hJ i (by omega)) (fun i h => hstep i (by omega))
    calc
      E (n+1) ≤ J n * Real.exp (k n) * E n := hstep n (by omega)
      _ ≤ (J n * Real.exp (k n)) * (E 0 * (∏ i ∈ Finset.range n, J i) *
          Real.exp (∑ i ∈ Finset.range n, k i)) :=
        mul_le_mul_of_nonneg_left hi (mul_nonneg (hJ n (by omega)) (Real.exp_pos _).le)
      _ = _ := by rw [Finset.prod_range_succ, Finset.sum_range_succ, Real.exp_add]; ring

section EnergyConsumer
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Actual finite energy endpoint bound: block growth and switches are derived
from the physical energy identity on one globally continued state. -/
theorem energy_partition_endpoint
    (n : ℕ) (R eta : ℝ) (lam d time : ℕ → ℝ)
    (u velocity gradient : ℝ → H) (P : ℕ → ℝ → ℝ)
    (hR : 0 < R) (heta : 0 < eta) (hlam : ∀ i ≤ n, 0 ≤ lam i)
    (hd : ∀ i < n, 0 ≤ d i) (htime : ∀ i < n, time i ≤ time (i+1))
    (hContinuous : ∀ i < n, ContinuousOn
      (fun t => Energy.energy R (lam i) eta (u t) (velocity t) (gradient t) (P i t))
      (Icc (time i) (time (i+1))))
    (hIdentity : ∀ i < n, ∀ t ∈ Ioo (time i) (time (i+1)),
      HasDerivAt (fun s => Energy.energy R (lam i) eta (u s) (velocity s) (gradient s) (P i s))
        (2 * (2 * lam i + eta) * inner ℝ (u t) (velocity t)) t)
    (hRayleigh : ∀ i < n, ∀ t ∈ Icc (time i) (time (i+1)),
      P i t - ‖gradient t‖^2 ≤ lam i * ‖u t‖^2)
    (hLambda : ∀ i < n, |lam (i+1) - lam i| ≤ d i)
    (hPotential : ∀ i < n, |P (i+1) (time (i+1)) - P i (time (i+1))| ≤
      d i * ‖u (time (i+1))‖^2) :
    Energy.energy R (lam n) eta (u (time n)) (velocity (time n)) (gradient (time n)) (P n (time n)) ≤
      Energy.energy R (lam 0) eta (u (time 0)) (velocity (time 0)) (gradient (time 0)) (P 0 (time 0)) *
      (∏ i ∈ Finset.range n, (1 + 3*d i/eta)) *
      Real.exp (2*R * ∑ i ∈ Finset.range n, (time (i+1)-time i) * Real.sqrt (lam i+eta)) := by
  let E : ℕ → ℝ := fun i => Energy.energy R (lam i) eta (u (time i))
    (velocity (time i)) (gradient (time i)) (P i (time i))
  have hJ (i : ℕ) (hi : i < n) : 0 ≤ 1 + 3*d i/eta := by
    have hdi := hd i hi
    positivity
  have hstep (i : ℕ) (hi : i < n) : E (i+1) ≤
      (1+3*d i/eta) * Real.exp ((2*R*Real.sqrt (lam i+eta))*(time (i+1)-time i)) * E i := by
    have hmem : time (i+1) ∈ Icc (time i) (time (i+1)) := ⟨htime i hi, le_rfl⟩
    have hg := Energy.energy_growth_on_block R (lam i) eta (time i) (time (i+1))
      u velocity gradient (P i) hR (hlam i (by omega)) heta (hContinuous i hi) (hIdentity i hi)
      (fun t ht => hRayleigh i hi t ⟨ht.1.le, ht.2.le⟩) (time (i+1)) hmem
    have hs := Energy.energy_switch_le R (lam i) (lam (i+1)) eta (d i)
      (u (time (i+1))) (velocity (time (i+1))) (gradient (time (i+1)))
      (P i (time (i+1))) (P (i+1) (time (i+1))) (hlam i (by omega)) heta (hd i hi)
      (hRayleigh i hi _ hmem) (hLambda i hi) (hPotential i hi)
    calc
      E (i+1) ≤ (1+3*d i/eta) * Energy.energy R (lam i) eta (u (time (i+1)))
          (velocity (time (i+1))) (gradient (time (i+1))) (P i (time (i+1))) := hs
      _ ≤ (1+3*d i/eta) * (E i *
          Real.exp ((2*R*Real.sqrt (lam i+eta))*(time (i+1)-time i))) :=
        mul_le_mul_of_nonneg_left hg (hJ i hi)
      _ = _ := by ring
  have hh := jump_chain_upper n E (fun i => 1+3*d i/eta)
    (fun i => (2*R*Real.sqrt (lam i+eta))*(time (i+1)-time i)) hJ hstep
  have hsum : (∑ i ∈ Finset.range n, (2*R*Real.sqrt (lam i+eta))*(time (i+1)-time i)) =
      2*R * ∑ i ∈ Finset.range n, (time (i+1)-time i)*Real.sqrt (lam i+eta) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hsum] at hh
  exact hh

end EnergyConsumer

/-- The square-root point estimate produces the actual polynomial prefactor. -/
theorem point_value_of_energy_bound (E E0 C0 K J R A z : ℝ)
    (hR : 0 ≤ R) (hC0 : 0 ≤ C0) (hK : 0 ≤ K) (hJ : 0 ≤ J)
    (hE : E ≤ E0 * J * Real.exp (2*R*A))
    (hE0 : E0 ≤ C0 * (1+R)) (hz : z^2 ≤ K*E) :
    |z| ≤ Real.sqrt (K*C0*J) * Real.sqrt (1+R) * Real.exp (R*A) := by
  have hE' : E ≤ C0*(1+R)*J*Real.exp (2*R*A) := hE.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hE0 hJ) (Real.exp_pos _).le)
  have hz' := hz.trans (mul_le_mul_of_nonneg_left hE' hK)
  have he : Real.exp (R*A)^2 = Real.exp (2*R*A) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hc : 0 ≤ K*C0*J := mul_nonneg (mul_nonneg hK hC0) hJ
  have hs : (Real.sqrt (K*C0*J) * Real.sqrt (1+R) * Real.exp (R*A))^2 =
      K*(C0*(1+R)*J*Real.exp (2*R*A)) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hc, Real.sq_sqrt (by linarith), he]
    ring
  apply (sq_le_sq₀ (abs_nonneg z) (by positivity)).1
  rw [sq_abs, hs]
  exact hz'

/-- The fixed square-root polynomial overhead vanishes after division by R. -/
def logOverhead (C R : ℝ) : ℝ := (Real.log C + Real.log (1+R)/2)/R

theorem logOverhead_tendsto (C : ℝ) : Tendsto (logOverhead C) atTop (𝓝 0) := by
  have hshift : Tendsto (fun R : ℝ => 1+R) atTop atTop := by
    simpa only [add_comm, id_eq] using (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id)
  have hl := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp hshift
  have heq (R : ℝ) : 1*(1+R)+(-1)=R := by ring
  have hl' : Tendsto (fun R : ℝ => Real.log (1+R)/R) atTop (𝓝 0) := by
    simpa only [Function.comp_def, pow_one, heq] using hl
  have hc : Tendsto (fun R : ℝ => Real.log C/R) atTop (𝓝 0) := tendsto_id.const_div_atTop _
  have hh : Tendsto (fun R : ℝ => Real.log C/R + (Real.log (1+R)/R)/2) atTop (𝓝 0) := by
    simpa using hc.add (hl'.div_const 2)
  convert hh using 1
  funext R
  dsimp [logOverhead]
  ring

private theorem log_polynomial_exponential (C A R : ℝ) (hC : 0 < C) (hR : 0 < R) :
    Real.log (C * Real.sqrt (1+R) * Real.exp (R*A))/R = A + logOverhead C R := by
  have hs : 0 < Real.sqrt (1+R) := Real.sqrt_pos.2 (by linarith)
  rw [Real.log_mul (mul_ne_zero hC.ne' hs.ne') (Real.exp_ne_zero _),
    Real.log_mul hC.ne' hs.ne', Real.log_sqrt (by linarith), Real.log_exp]
  dsimp [logOverhead]
  field_simp
  ring

/-- Uniformity retains the potential as an independent index. The one prefactor
and threshold are chosen before that index; the final rate is not a hypothesis. -/
theorem uniform_log_upper {V : Type*} (F : V → ℝ → ℝ) (rate : V → ℝ)
    (C R0 : ℝ) (hC : 0 < C)
    (hF : ∀ v R, R0 ≤ R → 0 < F v R)
    (hbound : ∀ v R, R0 ≤ R → F v R ≤ C * Real.sqrt (1+R) * Real.exp (R * rate v)) :
    ∀ ε > 0, ∃ Rε, max R0 1 ≤ Rε ∧
      ∀ R, Rε ≤ R → ∀ v, Real.log (F v R)/R ≤ rate v + ε := by
  intro ε hε
  obtain ⟨r, hr⟩ := eventually_atTop.1
    (Filter.Tendsto.eventually_lt_const hε (logOverhead_tendsto C))
  refine ⟨max r (max R0 1), le_max_right _ _, ?_⟩
  intro R hR v
  have hR0 : R0 ≤ R := (le_max_left R0 1).trans ((le_max_right r (max R0 1)).trans hR)
  have hR1 : 1 ≤ R := (le_max_right R0 1).trans ((le_max_right r (max R0 1)).trans hR)
  have hpos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hover := hr R ((le_max_left r (max R0 1)).trans hR)
  have hlog := div_le_div_of_nonneg_right (Real.log_le_log (hF v R hR0) (hbound v R hR0)) hpos.le
  rw [log_polynomial_exponential C (rate v) R hC hpos] at hlog
  linarith

/-- The lower rate follows from the actual amplitude recurrence, with fixed
partition and coefficients before taking the large-R limit. -/
theorem amplitude_log_lower (n : ℕ) (c delta mu : ℕ → ℝ) (L R0 : ℝ)
    (q : ℝ → ℕ → ℝ) (hc : ∀ i < n, 0 < c i)
    (hq0 : ∀ R, R0 ≤ R → 1 ≤ q R 0)
    (hstep : ∀ R, R0 ≤ R → ∀ i < n,
      c i * Real.cosh ((R*delta i-2*L)*mu i) * q R i ≤ q R (i+1)) :
    ∀ ε > 0, ∃ Rε, max R0 1 ≤ Rε ∧ ∀ R, Rε ≤ R →
      blockRate (Finset.range n) delta mu - ε ≤ Real.log (q R n)/R := by
  intro ε hε
  have hC := lowerPrefactor_pos (Finset.range n) c mu L (fun i hi => hc i (Finset.mem_range.mp hi))
  have ht := log_fixed_exponential_limit (lowerPrefactor (Finset.range n) c mu L)
    (blockRate (Finset.range n) delta mu) hC
  obtain ⟨r, hr⟩ := eventually_atTop.1
    (Filter.Tendsto.eventually_const_lt (show blockRate (Finset.range n) delta mu - ε <
      blockRate (Finset.range n) delta mu by linarith) ht)
  refine ⟨max r (max R0 1), le_max_right _ _, ?_⟩
  intro R hR
  have hR0 : R0 ≤ R := (le_max_left R0 1).trans ((le_max_right r (max R0 1)).trans hR)
  have hR1 : 1 ≤ R := (le_max_right R0 1).trans ((le_max_right r (max R0 1)).trans hR)
  have hb := amplitude_endpoint_lower n c delta mu (q R) L R hc (hq0 R hR0) (hstep R hR0)
  have hlog := div_le_div_of_nonneg_right (Real.log_le_log (mul_pos hC (Real.exp_pos _)) hb)
    (zero_le_one.trans hR1)
  exact (hr R ((le_max_left r (max R0 1)).trans hR)).le.trans hlog

section EnergyPointConsumer
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The actual finite energy family yields the explicit point-value prefactor. -/
theorem energy_partition_point_bound
    (n : ℕ) (R eta : ℝ) (lam d time : ℕ → ℝ)
    (u velocity gradient : ℝ → H) (P : ℕ → ℝ → ℝ)
    (hR : 0 < R) (heta : 0 < eta) (hlam : ∀ i ≤ n, 0 ≤ lam i)
    (hd : ∀ i < n, 0 ≤ d i) (htime : ∀ i < n, time i ≤ time (i+1))
    (hContinuous : ∀ i < n, ContinuousOn
      (fun t => Energy.energy R (lam i) eta (u t) (velocity t) (gradient t) (P i t))
      (Icc (time i) (time (i+1))))
    (hIdentity : ∀ i < n, ∀ t ∈ Ioo (time i) (time (i+1)),
      HasDerivAt (fun s => Energy.energy R (lam i) eta (u s) (velocity s) (gradient s) (P i s))
        (2 * (2 * lam i + eta) * inner ℝ (u t) (velocity t)) t)
    (hRayleigh : ∀ i < n, ∀ t ∈ Icc (time i) (time (i+1)),
      P i t - ‖gradient t‖^2 ≤ lam i * ‖u t‖^2)
    (hLambda : ∀ i < n, |lam (i+1) - lam i| ≤ d i)
    (hPotential : ∀ i < n, |P (i+1) (time (i+1)) - P i (time (i+1))| ≤
      d i * ‖u (time (i+1))‖^2)
    (C0 K z : ℝ) (hC0 : 0 ≤ C0) (hK : 0 ≤ K)
    (hInitial : Energy.energy R (lam 0) eta (u (time 0)) (velocity (time 0))
      (gradient (time 0)) (P 0 (time 0)) ≤ C0*(1+R))
    (hPoint : z^2 ≤ K * Energy.energy R (lam n) eta (u (time n)) (velocity (time n))
      (gradient (time n)) (P n (time n))) :
    |z| ≤ Real.sqrt (K*C0*(∏ i ∈ Finset.range n, (1+3*d i/eta))) * Real.sqrt (1+R) *
      Real.exp (R * ∑ i ∈ Finset.range n, (time (i+1)-time i)*Real.sqrt (lam i+eta)) := by
  refine point_value_of_energy_bound _ _ C0 K _ R _ z hR.le hC0 hK ?_ ?_ hInitial hPoint
  · apply Finset.prod_nonneg
    intro i hi
    have hdi := hd i (Finset.mem_range.mp hi)
    positivity
  · exact energy_partition_endpoint n R eta lam d time u velocity gradient P
      hR heta hlam hd htime hContinuous hIdentity hRayleigh hLambda hPotential

end EnergyPointConsumer

/-- Potential-indexed uniform rate bound from actual energy identities and
switch estimates. All prefactor data are fixed before R and before the potential. -/
theorem uniform_energy_log_upper {V H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (n : ℕ) (eta C0 K : ℝ) (d time : ℕ → ℝ) (lam : V → ℕ → ℝ)
    (u velocity gradient : V → ℝ → ℝ → H) (P : V → ℝ → ℕ → ℝ → ℝ) (F : V → ℝ → ℝ)
    (heta : 0 < eta) (hC0 : 0 < C0) (hK : 0 < K)
    (hlam : ∀ v i, i ≤ n → 0 ≤ lam v i) (hd : ∀ i < n, 0 ≤ d i)
    (htime : ∀ i < n, time i ≤ time (i+1))
    (hContinuous : ∀ v R, 1 ≤ R → ∀ i < n, ContinuousOn
      (fun t => Energy.energy R (lam v i) eta (u v R t) (velocity v R t) (gradient v R t) (P v R i t))
      (Icc (time i) (time (i+1))))
    (hIdentity : ∀ v R, 1 ≤ R → ∀ i < n, ∀ t ∈ Ioo (time i) (time (i+1)),
      HasDerivAt (fun s => Energy.energy R (lam v i) eta (u v R s) (velocity v R s) (gradient v R s) (P v R i s))
        (2*(2*lam v i+eta)*inner ℝ (u v R t) (velocity v R t)) t)
    (hRayleigh : ∀ v R, 1 ≤ R → ∀ i < n, ∀ t ∈ Icc (time i) (time (i+1)),
      P v R i t - ‖gradient v R t‖^2 ≤ lam v i * ‖u v R t‖^2)
    (hLambda : ∀ v i, i < n → |lam v (i+1)-lam v i| ≤ d i)
    (hPotential : ∀ v R, 1 ≤ R → ∀ i < n,
      |P v R (i+1) (time (i+1))-P v R i (time (i+1))| ≤ d i * ‖u v R (time (i+1))‖^2)
    (hInitial : ∀ v R, 1 ≤ R → Energy.energy R (lam v 0) eta (u v R (time 0))
      (velocity v R (time 0)) (gradient v R (time 0)) (P v R 0 (time 0)) ≤ C0*(1+R))
    (hPoint : ∀ v R, 1 ≤ R → (F v R)^2 ≤ K * Energy.energy R (lam v n) eta (u v R (time n))
      (velocity v R (time n)) (gradient v R (time n)) (P v R n (time n)))
    (hPositive : ∀ v R, 1 ≤ R → 0 < F v R) :
    ∀ ε > 0, ∃ Rε, 1 ≤ Rε ∧ ∀ R, Rε ≤ R → ∀ v,
      Real.log (F v R)/R ≤
        (∑ i ∈ Finset.range n, (time (i+1)-time i)*Real.sqrt (lam v i+eta)) + ε := by
  let C := Real.sqrt (K*C0*(∏ i ∈ Finset.range n, (1+3*d i/eta)))
  have hJ : 0 < ∏ i ∈ Finset.range n, (1+3*d i/eta) := by
    apply Finset.prod_pos
    intro i hi
    have hdi := hd i (Finset.mem_range.mp hi)
    positivity
  have hC : 0 < C := Real.sqrt_pos.2 (mul_pos (mul_pos hK hC0) hJ)
  have hbound (v : V) (R : ℝ) (hR : 1 ≤ R) :
      F v R ≤ C * Real.sqrt (1+R) * Real.exp
        (R * ∑ i ∈ Finset.range n, (time (i+1)-time i)*Real.sqrt (lam v i+eta)) := by
    have hh := energy_partition_point_bound n R eta (lam v) d time
      (u v R) (velocity v R) (gradient v R) (P v R)
      (lt_of_lt_of_le zero_lt_one hR) heta (hlam v) hd htime
      (hContinuous v R hR) (hIdentity v R hR) (hRayleigh v R hR)
      (hLambda v) (hPotential v R hR) C0 K (F v R) hC0.le hK.le
      (hInitial v R hR) (hPoint v R hR)
    exact (le_abs_self _).trans hh
  simpa only [max_self] using uniform_log_upper F
    (fun v => ∑ i ∈ Finset.range n, (time (i+1)-time i)*Real.sqrt (lam v i+eta))
    C 1 hC hPositive hbound

end SWEExactMomentsR4.Blocks
