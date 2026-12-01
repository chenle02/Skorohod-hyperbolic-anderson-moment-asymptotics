import SWEExactMomentsR4.Blocks
open SWEExactMomentsR4.Blocks
set_option autoImplicit false

-- At R=2,L=1,delta=mu=c=1 the actual block product is1.
-- Removing the exp(-2L sum mu) prefactor would demand exp(2)/2<=1.
example : Real.exp (2:ℝ)/2 ≤
    blockProduct ({0}:Finset ℕ) (fun _ => 1) (fun _ => 1) (fun _ => 1) 1 2 := by
  have hp : blockProduct ({0}:Finset ℕ) (fun _ => 1) (fun _ => 1) (fun _ => 1) 1 2 = 1 := by
    norm_num [blockProduct]
  rw [hp]
  have hn : ¬ Real.exp (2:ℝ)/2 ≤ 1 := by
    have he := Real.add_one_lt_exp (by norm_num : (2:ℝ) ≠ 0)
    intro h
    linarith
  simp only [iff_false_intro hn]
