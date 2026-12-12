module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section


/-! Elementary algebra used after the actual stopped-event loss bound.
The measure-theoretic recurrence is proved separately, not supplied as an
unproved stochastic law. This lemma itself is explicitly conditional on a
real sequence recurrence. -/
noncomputable section
open scoped BigOperators
namespace HarmonicMeasure.Approximation

theorem survival_le_exponential (a p : ℕ → ℝ) (ha : ∀ n,0 ≤ a n) (h0 : a 0 ≤ 1)
    (hStep : ∀ n,a (n+1)+p n*a n ≤ a n) (n : ℕ) :
    a n ≤ Real.exp (-(∑ j∈Finset.range n,p j)) := by
  induction n with
  | zero => simpa only [Finset.range_zero,Finset.sum_empty,neg_zero,Real.exp_zero] using h0
  | succ n ih =>
    have he := Real.add_one_le_exp (-(p n))
    have hFactor : 1-p n ≤ Real.exp (-(p n)) := by linarith only [he]
    have hMul := mul_le_mul_of_nonneg_right hFactor (ha n)
    calc
      a (n+1) ≤ Real.exp (-(p n))*a n := by nlinarith only [hStep n,hMul]
      _ ≤ Real.exp (-(p n))*Real.exp (-(∑ j∈Finset.range n,p j)) :=
        mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
      _ = Real.exp (-(∑ j∈Finset.range (n+1),p j)) := by
        rw [←Real.exp_add,Finset.sum_range_succ]
        congr 1
        ring

end HarmonicMeasure.Approximation
