module

public import SWEExactMomentsR6.SecondMomentSeries
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic

@[expose] public section
set_option autoImplicit false

open SWER6Amplitude

namespace SWEColored

private def coneEdge (R : ℝ) (p q : ℝ × ℝ) : Prop :=
  |q.2 - p.2| < R * (q.1 - p.1)

private theorem coneEdge_time_lt {R : ℝ} (hR : 0 < R) {p q : ℝ × ℝ}
    (h : coneEdge R p q) : p.1 < q.1 := by
  have hpos := (abs_nonneg _).trans_lt h
  by_contra! htime
  exact hpos.not_ge (mul_nonpos_of_nonneg_of_nonpos hR.le (sub_nonpos.mpr htime))

private theorem coneEdge_trans {R : ℝ} {p q r : ℝ × ℝ}
    (hpq : coneEdge R p q) (hqr : coneEdge R q r) : coneEdge R p r := by
  unfold coneEdge at *
  calc
    |r.2 - p.2| = |(q.2 - p.2) + (r.2 - q.2)| := by congr 1; ring
    _ ≤ |q.2 - p.2| + |r.2 - q.2| := abs_add_le _ _
    _ < R * (q.1 - p.1) + R * (r.1 - q.1) := add_lt_add hpq hqr
    _ = R * (r.1 - p.1) := by ring

private theorem orderedWaveKernel_eq_weight_of_edges {n : ℕ} {R : ℝ} (hR : 0 < R)
    (p : Fin n → ℝ × ℝ) (z : ℝ × ℝ) (hpos : ∀ i, 0 < (p i).1)
    (hedge : ∀ i : Fin n, coneEdge R (p i) (Fin.snoc (α := fun _ => ℝ × ℝ) p z i.succ)) :
    orderedWaveKernel R p z = (1 / (2 * R)) ^ n := by
  have hord (i : Fin n) : 0 < (p i).1 ∧ (p i).1 < (Fin.snoc (α := fun _ => ℝ × ℝ) p z i.succ).1 :=
    ⟨hpos i, coneEdge_time_lt hR (hedge i)⟩
  have hstep (i : Fin n) :
      waveKernel R ((Fin.snoc (α := fun _ => ℝ × ℝ) p z i.succ).1 - (p i).1)
        ((Fin.snoc (α := fun _ => ℝ × ℝ) p z i.succ).2 - (p i).2) = 1 / (2 * R) :=
    ite_eq_left (hedge i)
  simp only [orderedWaveKernel, ite_eq_left hord, hstep, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

private theorem orderedWaveKernel_edges_of_ne_zero {n : ℕ} {R : ℝ}
    {p : Fin n → ℝ × ℝ} {z : ℝ × ℝ} (h : orderedWaveKernel R p z ≠ 0) :
    (∀ i, 0 < (p i).1) ∧ (∀ i : Fin n, coneEdge R (p i) (Fin.snoc (α := fun _ => ℝ × ℝ) p z i.succ)) := by
  classical
  simp only [orderedWaveKernel] at h
  split at h
  · rename_i ho
    refine ⟨fun i => (ho i).1, fun i => ?_⟩
    by_contra hi
    exact h (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi))
  · contradiction

private def validDiagonalChain {n : ℕ} (R : ℝ) (p : Fin n → ℝ × ℝ) : Prop :=
  (∀ i, 0 < (p i).1 ∧ coneEdge R (p i) (1, 0)) ∧
  Function.Injective (fun i => (p i).1) ∧
  ∀ i j, (p i).1 < (p j).1 → coneEdge R (p i) (p j)

private theorem valid_of_nonzero_permutation {n : ℕ} {R : ℝ} (hR : 0 < R)
    {p : Fin n → ℝ × ℝ} {σ : Equiv.Perm (Fin n)}
    (h : orderedWaveKernel R (fun i => p (σ i)) (1, 0) ≠ 0) :
    validDiagonalChain R p ∧ σ = Tuple.sort (fun i => (p i).1) := by
  obtain ⟨hpos, he⟩ := orderedWaveKernel_edges_of_ne_zero h
  let q : Fin (n+1) → ℝ × ℝ := Fin.snoc (α := fun _ => ℝ × ℝ) (fun i => p (σ i)) (1, 0)
  have ht : IsTrans (ℝ × ℝ) (coneEdge R) := ⟨fun _ _ _ => coneEdge_trans⟩
  have hq : ∀ ⦃i j⦄, i < j → coneEdge R (q i) (q j) :=
    (Fin.liftFun_iff_succ (coneEdge R) (f := q)).2 (by
      intro i
      simpa only [q, Fin.snoc_castSucc] using he i)
  have hs : StrictMono (fun i => (p (σ i)).1) := by
    intro i j hij
    have he' := hq (Fin.castSucc_lt_castSucc_iff.mpr hij)
    exact coneEdge_time_lt hR (by simpa only [q, Fin.snoc_castSucc] using he')
  refine ⟨⟨?_, ?_, ?_⟩, Tuple.eq_sort_iff.2 ⟨hs.monotone, ?_⟩⟩
  · intro i
    have he' := hq ((σ.symm i).castSucc_lt_last)
    exact ⟨by simpa using hpos (σ.symm i), by simpa [q] using he'⟩
  · intro i j hij
    have hEq : (p (σ (σ.symm i))).1 = (p (σ (σ.symm j))).1 := by simpa using hij
    exact σ.symm.injective (hs.injective hEq)
  · intro i j hij
    have hlt : σ.symm i < σ.symm j :=
      hs.lt_iff_lt.mp (by simpa using hij)
    have he' := hq (Fin.castSucc_lt_castSucc_iff.mpr hlt)
    simpa [q] using he'
  · intro i j hij hEq
    exact ((hs hij).ne hEq).elim

private theorem orderedWaveKernel_sort_of_valid {n : ℕ} {R : ℝ} (hR : 0 < R)
    {p : Fin n → ℝ × ℝ} (h : validDiagonalChain R p) :
    orderedWaveKernel R (fun i => p (Tuple.sort (fun j => (p j).1) i)) (1, 0) =
      (1 / (2 * R)) ^ n := by
  let f : Fin n → ℝ := fun i => (p i).1
  let σ := Tuple.sort f
  have hmono : Monotone (f ∘ σ) := Tuple.monotone_sort f
  have hstrict : StrictMono (f ∘ σ) :=
    hmono.strictMono_of_injective (h.2.1.comp σ.injective)
  change orderedWaveKernel R (fun i => p (σ i)) (1, 0) = _
  apply orderedWaveKernel_eq_weight_of_edges hR _ _ (fun i => (h.1 (σ i)).1)
  intro i
  by_cases hi : i.succ = Fin.last n
  · rw [hi, Fin.snoc_last]
    exact (h.1 (σ i)).2
  · obtain ⟨j, hj⟩ := Fin.eq_castSucc_of_ne_last hi
    rw [← hj, Fin.snoc_castSucc]
    have hij : i < j := Fin.castSucc_lt_castSucc_iff.mp
      (hj ▸ i.castSucc_lt_succ)
    exact h.2.2 _ _ (hstrict hij)

private theorem diagonalChainKernel_eq_ite_of_valid {n : ℕ} {R : ℝ} (hR : 0 < R)
    (p : Fin n → ℝ × ℝ) [Decidable (validDiagonalChain R p)] :
    diagonalChainKernel R p = if validDiagonalChain R p then (1 / (2 * R)) ^ n else 0 := by
  classical
  by_cases hp : validDiagonalChain R p
  · rw [ite_eq_left hp, diagonalChainKernel]
    let σ := Tuple.sort (fun i => (p i).1)
    calc
      _ = orderedWaveKernel R (fun i => p (σ i)) (1, 0) := by
        apply Finset.sum_eq_single σ
        · intro τ _ hτ
          by_contra hNZ
          exact hτ (valid_of_nonzero_permutation hR hNZ).2
        · simp
      _ = _ := orderedWaveKernel_sort_of_valid hR hp
  · rw [ite_eq_right hp, diagonalChainKernel]
    apply Finset.sum_eq_zero
    intro σ _
    by_contra hNZ
    exact hp (valid_of_nonzero_permutation hR hNZ).1

private theorem validDiagonalChain_comp {n m : ℕ} {R : ℝ} {p : Fin n → ℝ × ℝ}
    (h : validDiagonalChain R p) (e : Fin m ↪ Fin n) :
    validDiagonalChain R (p ∘ e) :=
  ⟨fun i => h.1 (e i), h.2.1.comp e.injective, fun i j => h.2.2 (e i) (e j)⟩

/-- Deleting points of a chronological cone chain preserves each retained
edge constraint. The factorial symmetrization is therefore bounded by the
product of the two factorial symmetrizations on the retained subchains. -/
theorem diagonalChainKernel_append_le {n m : ℕ} {R : ℝ} (hR : 0 < R)
    (z : Fin n → ℝ × ℝ) (w : Fin m → ℝ × ℝ) :
    diagonalChainKernel R (Fin.append z w) ≤
      diagonalChainKernel R z * diagonalChainKernel R w := by
  classical
  by_cases h : validDiagonalChain R (Fin.append z w)
  · have hz : validDiagonalChain R z := by
      simpa only [Function.comp_def, Fin.coe_castAddEmb, Fin.append_left] using
        validDiagonalChain_comp h (Fin.castAddEmb m)
    have hw : validDiagonalChain R w := by
      simpa only [Function.comp_def, Fin.natAddEmb_apply, Fin.append_right] using
        validDiagonalChain_comp h (Fin.natAddEmb n)
    rw [diagonalChainKernel_eq_ite_of_valid hR, diagonalChainKernel_eq_ite_of_valid hR z,
      diagonalChainKernel_eq_ite_of_valid hR w, ite_eq_left h, ite_eq_left hz, ite_eq_left hw, pow_add]
  · rw [diagonalChainKernel_eq_ite_of_valid hR, ite_eq_right h]
    exact mul_nonneg (diagonalChainKernel_nonneg hR _) (diagonalChainKernel_nonneg hR _)

/-- A nonzero ordered kernel chooses the same permutation for any two
chains that share their time coordinates. -/
theorem orderedWaveKernel_perm_eq_of_common_times {n : ℕ} {R : ℝ} (hR : 0 < R)
    {p q : Fin n → ℝ × ℝ} {σ τ : Equiv.Perm (Fin n)}
    (ht : ∀ i, (p i).1 = (q i).1)
    (hσ : orderedWaveKernel R (fun i => p (σ i)) (1, 0) ≠ 0)
    (hτ : orderedWaveKernel R (fun i => q (τ i)) (1, 0) ≠ 0) :
    σ = τ := by
  rw [(valid_of_nonzero_permutation hR hσ).2, (valid_of_nonzero_permutation hR hτ).2,
    funext ht]

/-- Every vertex of a nonzero ordered kernel lies in the backward cone
of the observation. This follows by composing the adjacent cone edges. -/
theorem orderedWaveKernel_backwardCone {n : ℕ} {R : ℝ} (hR : 0 < R)
    {p : Fin n → ℝ × ℝ} {z : ℝ × ℝ} (h : orderedWaveKernel R p z ≠ 0) (i : Fin n) :
    0 < (p i).1 ∧ (p i).1 < z.1 ∧ |z.2-(p i).2| < R * (z.1-(p i).1) := by
  obtain ⟨hpos, hedge⟩ := orderedWaveKernel_edges_of_ne_zero h
  let q := Fin.snoc (α := fun _ => ℝ × ℝ) p z
  have ht : IsTrans (ℝ × ℝ) (coneEdge R) := ⟨fun _ _ _ => coneEdge_trans⟩
  have hq : ∀ ⦃i j⦄, i < j → coneEdge R (q i) (q j) :=
    (Fin.liftFun_iff_succ (coneEdge R) (f := q)).2 (by
      intro j
      simpa only [q, Fin.snoc_castSucc] using hedge j)
  have hz : coneEdge R (p i) z := by
    simpa only [q, Fin.snoc_castSucc, Fin.snoc_last] using hq i.castSucc_lt_last
  exact ⟨hpos i, coneEdge_time_lt hR hz, hz⟩

end SWEColored
