import Mathlib
import SWEExactMomentsR4.Blocks

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Finset Filter Metric Topology
open scoped ENNReal MeasureTheory BigOperators Topology
universe u_1 u_2 u_3

namespace SWECompanionAudit.SWEExactMomentsR4.Energy
variable {H : Type*} [NormedAddCommGroup H]
def energy (R lam eta : ℝ) (u velocity gradient : H) (P : ℝ) : ℝ :=
  ‖velocity‖ ^ 2 / R ^ 2 + ‖gradient‖ ^ 2 + (2 * lam + eta) * ‖u‖ ^ 2 - P
end SWECompanionAudit.SWEExactMomentsR4.Energy

namespace SWECompanionAudit.SWEExactMomentsR4.Blocks
variable {ι : Type*}
def blockProduct (s : Finset ι) (c delta mu : ι → ℝ) (L R : ℝ) : ℝ :=
  ∏ i ∈ s, c i * Real.cosh ((R * delta i - 2 * L) * mu i)
end SWECompanionAudit.SWEExactMomentsR4.Blocks

namespace SWECompanionAudit.SWEExactMomentsR4.Blocks
variable {ι : Type*}
def blockRate (s : Finset ι) (delta mu : ι → ℝ) : ℝ := ∑ i ∈ s, delta i * mu i
end SWECompanionAudit.SWEExactMomentsR4.Blocks

namespace SWECompanionAudit.SWEExactMomentsR4.Blocks
variable {ι : Type*}
def lowerPrefactor (s : Finset ι) (c mu : ι → ℝ) (L : ℝ) : ℝ :=
  (∏ i ∈ s, c i / 2) * Real.exp (-2 * L * ∑ i ∈ s, mu i)
end SWECompanionAudit.SWEExactMomentsR4.Blocks

namespace SWECompanionAudit.SWEExactMomentsR4.Blocks
variable {ι : Type*}
def upperPrefactor (s : Finset ι) (c mu : ι → ℝ) (L : ℝ) : ℝ :=
  (∏ i ∈ s, c i) * Real.exp (-2 * L * ∑ i ∈ s, mu i)
end SWECompanionAudit.SWEExactMomentsR4.Blocks

namespace SWECompanionAudit.SWEExactMomentsR4.Blocks
variable {ι : Type*}
def logOverhead (C R : ℝ) : ℝ := (Real.log C + Real.log (1+R)/2)/R
end SWECompanionAudit.SWEExactMomentsR4.Blocks

/-- Original: SWEExactMomentsR4.Blocks.lowerPrefactor_pos; SWEExactMomentsR4/Blocks.lean:26. -/
theorem SWECompanionAudit.SWEExactMomentsR4.Blocks.lowerPrefactor_pos :
  (∀ {ι : Type u_1} (s : Finset ι) (c mu : ι → ℝ) (L : ℝ),
          (∀ i ∈ s, 0 < c i) → 0 < SWECompanionAudit.SWEExactMomentsR4.Blocks.lowerPrefactor s c mu L) :=
  @_root_.SWEExactMomentsR4.Blocks.lowerPrefactor_pos

/-- Original: SWEExactMomentsR4.Blocks.upperPrefactor_pos; SWEExactMomentsR4/Blocks.lean:30. -/
theorem SWECompanionAudit.SWEExactMomentsR4.Blocks.upperPrefactor_pos :
  (∀ {ι : Type u_1} (s : Finset ι) (c mu : ι → ℝ) (L : ℝ),
          (∀ i ∈ s, 0 < c i) → 0 < SWECompanionAudit.SWEExactMomentsR4.Blocks.upperPrefactor s c mu L) :=
  @_root_.SWEExactMomentsR4.Blocks.upperPrefactor_pos

/-- Original: SWEExactMomentsR4.Blocks.blockProduct_lower; SWEExactMomentsR4/Blocks.lean:48. -/
theorem SWECompanionAudit.SWEExactMomentsR4.Blocks.blockProduct_lower :
  (∀ {ι : Type u_1} (s : Finset ι) (c delta mu : ι → ℝ) (L R : ℝ),
          (∀ i ∈ s, 0 < c i) →
            SWECompanionAudit.SWEExactMomentsR4.Blocks.lowerPrefactor s c mu L *
                Real.exp (R * SWECompanionAudit.SWEExactMomentsR4.Blocks.blockRate s delta mu) ≤
              SWECompanionAudit.SWEExactMomentsR4.Blocks.blockProduct s c delta mu L R) :=
  @_root_.SWEExactMomentsR4.Blocks.blockProduct_lower

/-- Original: SWEExactMomentsR4.Blocks.reservation_threshold; SWEExactMomentsR4/Blocks.lean:67. -/
theorem SWECompanionAudit.SWEExactMomentsR4.Blocks.reservation_threshold :
  (∀ {ι : Type u_1} (s : Finset ι) (delta : ι → ℝ) (L R : ℝ),
          0 ≤ L → (∀ i ∈ s, 0 < delta i) → ∑ i ∈ s, 2 * L / delta i ≤ R → ∀ i ∈ s, 2 * L ≤ R * delta i) :=
  @_root_.SWEExactMomentsR4.Blocks.reservation_threshold

/-- Original: SWEExactMomentsR4.Blocks.blockProduct_upper; SWEExactMomentsR4/Blocks.lean:78. -/
theorem SWECompanionAudit.SWEExactMomentsR4.Blocks.blockProduct_upper :
  (∀ {ι : Type u_1} (s : Finset ι) (c delta mu : ι → ℝ) (L R : ℝ),
          (∀ i ∈ s, 0 < c i) →
            (∀ i ∈ s, 0 ≤ mu i) →
              (∀ i ∈ s, 2 * L ≤ R * delta i) →
                SWECompanionAudit.SWEExactMomentsR4.Blocks.blockProduct s c delta mu L R ≤
                  SWECompanionAudit.SWEExactMomentsR4.Blocks.upperPrefactor s c mu L *
                    Real.exp (R * SWECompanionAudit.SWEExactMomentsR4.Blocks.blockRate s delta mu)) :=
  @_root_.SWEExactMomentsR4.Blocks.blockProduct_upper

/-- Original: SWEExactMomentsR4.Blocks.log_fixed_exponential_limit; SWEExactMomentsR4/Blocks.lean:95. -/
theorem SWECompanionAudit.SWEExactMomentsR4.Blocks.log_fixed_exponential_limit :
  (∀ (C A : ℝ),
          0 < C → Filter.Tendsto (fun (R : ℝ) => Real.log (C * Real.exp (R * A)) / R) Filter.atTop (nhds A)) :=
  @_root_.SWEExactMomentsR4.Blocks.log_fixed_exponential_limit

/-- Original: SWEExactMomentsR4.Blocks.blockProduct_log_limit; SWEExactMomentsR4/Blocks.lean:107. -/
theorem SWECompanionAudit.SWEExactMomentsR4.Blocks.blockProduct_log_limit :
  (∀ {ι : Type u_1} (s : Finset ι) (c delta mu : ι → ℝ) (L : ℝ),
          (∀ i ∈ s, 0 < c i) →
            (∀ i ∈ s, 0 < delta i) →
              (∀ i ∈ s, 0 ≤ mu i) →
                0 ≤ L →
                  Filter.Tendsto
                    (fun (R : ℝ) => Real.log (SWECompanionAudit.SWEExactMomentsR4.Blocks.blockProduct s c delta mu L R) / R)
                    Filter.atTop (nhds (SWECompanionAudit.SWEExactMomentsR4.Blocks.blockRate s delta mu))) :=
  @_root_.SWEExactMomentsR4.Blocks.blockProduct_log_limit

/-- Original: SWEExactMomentsR4.Blocks.amplitude_product_lower; SWEExactMomentsR4/Blocks.lean:130. -/
theorem SWECompanionAudit.SWEExactMomentsR4.Blocks.amplitude_product_lower :
  (∀ (n : ℕ) (a q : ℕ → ℝ),
          (∀ i < n, 0 ≤ a i) → (∀ i < n, a i * q i ≤ q (i + 1)) → q 0 * ∏ i ∈ Finset.range n, a i ≤ q n) :=
  @_root_.SWEExactMomentsR4.Blocks.amplitude_product_lower

/-- Original: SWEExactMomentsR4.Blocks.amplitude_endpoint_lower; SWEExactMomentsR4/Blocks.lean:143. -/
theorem SWECompanionAudit.SWEExactMomentsR4.Blocks.amplitude_endpoint_lower :
  (∀ (n : ℕ) (c delta mu q : ℕ → ℝ) (L R : ℝ),
          (∀ i < n, 0 < c i) →
            1 ≤ q 0 →
              (∀ i < n, c i * Real.cosh ((R * delta i - 2 * L) * mu i) * q i ≤ q (i + 1)) →
                SWECompanionAudit.SWEExactMomentsR4.Blocks.lowerPrefactor (Finset.range n) c mu L *
                    Real.exp (R * SWECompanionAudit.SWEExactMomentsR4.Blocks.blockRate (Finset.range n) delta mu) ≤
                  q n) :=
  @_root_.SWEExactMomentsR4.Blocks.amplitude_endpoint_lower

/-- Original: SWEExactMomentsR4.Blocks.jump_chain_upper; SWEExactMomentsR4/Blocks.lean:159. -/
theorem SWECompanionAudit.SWEExactMomentsR4.Blocks.jump_chain_upper :
  (∀ (n : ℕ) (E J k : ℕ → ℝ),
          (∀ i < n, 0 ≤ J i) →
            (∀ i < n, E (i + 1) ≤ J i * Real.exp (k i) * E i) →
              E n ≤ (E 0 * ∏ i ∈ Finset.range n, J i) * Real.exp (∑ i ∈ Finset.range n, k i)) :=
  @_root_.SWEExactMomentsR4.Blocks.jump_chain_upper

/-- Original: SWEExactMomentsR4.Blocks.energy_partition_endpoint; SWEExactMomentsR4/Blocks.lean:179. -/
theorem SWECompanionAudit.SWEExactMomentsR4.Blocks.energy_partition_endpoint :
  (∀ {H : Type u_2} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℝ H] (n : ℕ) (R eta : ℝ)
          (lam d time : ℕ → ℝ) (u velocity gradient : ℝ → H) (P : ℕ → ℝ → ℝ),
          0 < R →
            0 < eta →
              (∀ i ≤ n, 0 ≤ lam i) →
                (∀ i < n, 0 ≤ d i) →
                  (∀ i < n, time i ≤ time (i + 1)) →
                    (∀ i < n,
                        ContinuousOn (Y := ℝ)
                          (fun t =>
                            SWECompanionAudit.SWEExactMomentsR4.Energy.energy R (lam i) eta (u t) (velocity t) (gradient t)
                              (P i t))
                          (Set.Icc (time i) (time (i + 1)))) →
                      (∀ i < n,
                          ∀ t ∈ Set.Ioo (time i) (time (i + 1)),
                            HasDerivAt
                              (fun s =>
                                SWECompanionAudit.SWEExactMomentsR4.Energy.energy R (lam i) eta (u s) (velocity s)
                                  (gradient s) (P i s))
                              (2 * (2 * lam i + eta) * Inner.inner ℝ (u t) (velocity t)) t) →
                        (∀ i < n,
                            ∀ t ∈ Set.Icc (time i) (time (i + 1)),
                              P i t - ‖gradient t‖ ^ 2 ≤ lam i * ‖u t‖ ^ 2) →
                          (∀ i < n, |lam (i + 1) - lam i| ≤ d i) →
                            (∀ i < n,
                                |P (i + 1) (time (i + 1)) - P i (time (i + 1))| ≤
                                  d i * ‖u (time (i + 1))‖ ^ 2) →
                              SWECompanionAudit.SWEExactMomentsR4.Energy.energy R (lam n) eta (u (time n)) (velocity (time n))
                                  (gradient (time n)) (P n (time n)) ≤
                                (SWECompanionAudit.SWEExactMomentsR4.Energy.energy R (lam 0) eta (u (time 0))
                                      (velocity (time 0)) (gradient (time 0)) (P 0 (time 0)) *
                                    ∏ i ∈ Finset.range n, (1 + 3 * d i / eta)) *
                                  Real.exp
                                    (2 * R * ∑ i ∈ Finset.range n, (time (i + 1) - time i) * √(lam i + eta))) :=
  @_root_.SWEExactMomentsR4.Blocks.energy_partition_endpoint

/-- Original: SWEExactMomentsR4.Blocks.point_value_of_energy_bound; SWEExactMomentsR4/Blocks.lean:235. -/
theorem SWECompanionAudit.SWEExactMomentsR4.Blocks.point_value_of_energy_bound :
  (∀ (E E0 C0 K J R A z : ℝ),
          0 ≤ R →
            0 ≤ C0 →
              0 ≤ K →
                0 ≤ J →
                  E ≤ E0 * J * Real.exp (2 * R * A) →
                    E0 ≤ C0 * (1 + R) → z ^ 2 ≤ K * E → |z| ≤ √(K * C0 * J) * √(1 + R) * Real.exp (R * A)) :=
  @_root_.SWEExactMomentsR4.Blocks.point_value_of_energy_bound

/-- Original: SWEExactMomentsR4.Blocks.logOverhead_tendsto; SWEExactMomentsR4/Blocks.lean:259. -/
theorem SWECompanionAudit.SWEExactMomentsR4.Blocks.logOverhead_tendsto :
  (∀ (C : ℝ), Filter.Tendsto (SWECompanionAudit.SWEExactMomentsR4.Blocks.logOverhead C) Filter.atTop (nhds 0)) :=
  @_root_.SWEExactMomentsR4.Blocks.logOverhead_tendsto

/-- Original: SWEExactMomentsR4.Blocks.uniform_log_upper; SWEExactMomentsR4/Blocks.lean:285. -/
theorem SWECompanionAudit.SWEExactMomentsR4.Blocks.uniform_log_upper :
  (∀ {V : Type u_2} (F : V → ℝ → ℝ) (rate : V → ℝ) (C R0 : ℝ),
          0 < C →
            (∀ (v : V) (R : ℝ), R0 ≤ R → 0 < F v R) →
              (∀ (v : V) (R : ℝ), R0 ≤ R → F v R ≤ C * √(1 + R) * Real.exp (R * rate v)) →
                ∀ ε > 0,
                  ∃ Rε, Max.max R0 1 ≤ Rε ∧ ∀ (R : ℝ), Rε ≤ R → ∀ (v : V), Real.log (F v R) / R ≤ rate v + ε) :=
  @_root_.SWEExactMomentsR4.Blocks.uniform_log_upper

/-- Original: SWEExactMomentsR4.Blocks.amplitude_log_lower; SWEExactMomentsR4/Blocks.lean:306. -/
theorem SWECompanionAudit.SWEExactMomentsR4.Blocks.amplitude_log_lower :
  (∀ (n : ℕ) (c delta mu : ℕ → ℝ) (L R0 : ℝ) (q : ℝ → ℕ → ℝ),
          (∀ i < n, 0 < c i) →
            (∀ (R : ℝ), R0 ≤ R → 1 ≤ q R 0) →
              (∀ (R : ℝ),
                  R0 ≤ R → ∀ i < n, c i * Real.cosh ((R * delta i - 2 * L) * mu i) * q R i ≤ q R (i + 1)) →
                ∀ ε > 0,
                  ∃ Rε,
                    Max.max R0 1 ≤ Rε ∧
                      ∀ (R : ℝ),
                        Rε ≤ R →
                          SWECompanionAudit.SWEExactMomentsR4.Blocks.blockRate (Finset.range n) delta mu - ε ≤
                            Real.log (q R n) / R) :=
  @_root_.SWEExactMomentsR4.Blocks.amplitude_log_lower

/-- Original: SWEExactMomentsR4.Blocks.energy_partition_point_bound; SWEExactMomentsR4/Blocks.lean:333. -/
theorem SWECompanionAudit.SWEExactMomentsR4.Blocks.energy_partition_point_bound :
  (∀ {H : Type u_2} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℝ H] (n : ℕ) (R eta : ℝ)
          (lam d time : ℕ → ℝ) (u velocity gradient : ℝ → H) (P : ℕ → ℝ → ℝ),
          0 < R →
            0 < eta →
              (∀ i ≤ n, 0 ≤ lam i) →
                (∀ i < n, 0 ≤ d i) →
                  (∀ i < n, time i ≤ time (i + 1)) →
                    (∀ i < n,
                        ContinuousOn (Y := ℝ)
                          (fun t =>
                            SWECompanionAudit.SWEExactMomentsR4.Energy.energy R (lam i) eta (u t) (velocity t) (gradient t)
                              (P i t))
                          (Set.Icc (time i) (time (i + 1)))) →
                      (∀ i < n,
                          ∀ t ∈ Set.Ioo (time i) (time (i + 1)),
                            HasDerivAt
                              (fun s =>
                                SWECompanionAudit.SWEExactMomentsR4.Energy.energy R (lam i) eta (u s) (velocity s)
                                  (gradient s) (P i s))
                              (2 * (2 * lam i + eta) * Inner.inner ℝ (u t) (velocity t)) t) →
                        (∀ i < n,
                            ∀ t ∈ Set.Icc (time i) (time (i + 1)),
                              P i t - ‖gradient t‖ ^ 2 ≤ lam i * ‖u t‖ ^ 2) →
                          (∀ i < n, |lam (i + 1) - lam i| ≤ d i) →
                            (∀ i < n,
                                |P (i + 1) (time (i + 1)) - P i (time (i + 1))| ≤
                                  d i * ‖u (time (i + 1))‖ ^ 2) →
                              ∀ (C0 K z : ℝ),
                                0 ≤ C0 →
                                  0 ≤ K →
                                    SWECompanionAudit.SWEExactMomentsR4.Energy.energy R (lam 0) eta (u (time 0))
                                          (velocity (time 0)) (gradient (time 0)) (P 0 (time 0)) ≤
                                        C0 * (1 + R) →
                                      z ^ 2 ≤
                                          K *
                                            SWECompanionAudit.SWEExactMomentsR4.Energy.energy R (lam n) eta (u (time n))
                                              (velocity (time n)) (gradient (time n)) (P n (time n)) →
                                        |z| ≤
                                          √(K * C0 * ∏ i ∈ Finset.range n, (1 + 3 * d i / eta)) * √(1 + R) *
                                            Real.exp
                                              (R *
                                                ∑ i ∈ Finset.range n,
                                                  (time (i + 1) - time i) * √(lam i + eta))) :=
  @_root_.SWEExactMomentsR4.Blocks.energy_partition_point_bound

/-- Original: SWEExactMomentsR4.Blocks.uniform_energy_log_upper; SWEExactMomentsR4/Blocks.lean:368. -/
theorem SWECompanionAudit.SWEExactMomentsR4.Blocks.uniform_energy_log_upper :
  (∀ {V : Type u_2} {H : Type u_3} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℝ H]
          (n : ℕ) (eta C0 K : ℝ) (d time : ℕ → ℝ) (lam : V → ℕ → ℝ) (u velocity gradient : V → ℝ → ℝ → H)
          (P : V → ℝ → ℕ → ℝ → ℝ) (F : V → ℝ → ℝ),
          0 < eta →
            0 < C0 →
              0 < K →
                (∀ (v : V), ∀ i ≤ n, 0 ≤ lam v i) →
                  (∀ i < n, 0 ≤ d i) →
                    (∀ i < n, time i ≤ time (i + 1)) →
                      (∀ (v : V) (R : ℝ),
                          1 ≤ R →
                            ∀ i < n,
                              ContinuousOn (Y := ℝ)
                                (fun t =>
                                  SWECompanionAudit.SWEExactMomentsR4.Energy.energy R (lam v i) eta (u v R t) (velocity v R t)
                                    (gradient v R t) (P v R i t))
                                (Set.Icc (time i) (time (i + 1)))) →
                        (∀ (v : V) (R : ℝ),
                            1 ≤ R →
                              ∀ i < n,
                                ∀ t ∈ Set.Ioo (time i) (time (i + 1)),
                                  HasDerivAt
                                    (fun s =>
                                      SWECompanionAudit.SWEExactMomentsR4.Energy.energy R (lam v i) eta (u v R s)
                                        (velocity v R s) (gradient v R s) (P v R i s))
                                    (2 * (2 * lam v i + eta) * Inner.inner ℝ (u v R t) (velocity v R t))
                                    t) →
                          (∀ (v : V) (R : ℝ),
                              1 ≤ R →
                                ∀ i < n,
                                  ∀ t ∈ Set.Icc (time i) (time (i + 1)),
                                    P v R i t - ‖gradient v R t‖ ^ 2 ≤ lam v i * ‖u v R t‖ ^ 2) →
                            (∀ (v : V), ∀ i < n, |lam v (i + 1) - lam v i| ≤ d i) →
                              (∀ (v : V) (R : ℝ),
                                  1 ≤ R →
                                    ∀ i < n,
                                      |P v R (i + 1) (time (i + 1)) - P v R i (time (i + 1))| ≤
                                        d i * ‖u v R (time (i + 1))‖ ^ 2) →
                                (∀ (v : V) (R : ℝ),
                                    1 ≤ R →
                                      SWECompanionAudit.SWEExactMomentsR4.Energy.energy R (lam v 0) eta (u v R (time 0))
                                          (velocity v R (time 0)) (gradient v R (time 0))
                                          (P v R 0 (time 0)) ≤
                                        C0 * (1 + R)) →
                                  (∀ (v : V) (R : ℝ),
                                      1 ≤ R →
                                        F v R ^ 2 ≤
                                          K *
                                            SWECompanionAudit.SWEExactMomentsR4.Energy.energy R (lam v n) eta (u v R (time n))
                                              (velocity v R (time n)) (gradient v R (time n))
                                              (P v R n (time n))) →
                                    (∀ (v : V) (R : ℝ), 1 ≤ R → 0 < F v R) →
                                      ∀ ε > 0,
                                        ∃ Rε,
                                          1 ≤ Rε ∧
                                            ∀ (R : ℝ),
                                              Rε ≤ R →
                                                ∀ (v : V),
                                                  Real.log (F v R) / R ≤
                                                    ∑ i ∈ Finset.range n,
                                                        (time (i + 1) - time i) * √(lam v i + eta) +
                                                      ε) :=
  @_root_.SWEExactMomentsR4.Blocks.uniform_energy_log_upper
