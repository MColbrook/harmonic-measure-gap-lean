module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic

@[expose] public section


/-!
# Scalar spectral comparison for contact Jacobians

The eigenvalues here are arbitrary real numbers with the paper's exact trace
and positive contact factors. No determinant comparison is assumed. The
rational supporting-line identity below proves the convexity estimate used
in Section 5. Matrix/contact geometry and its area formula are separate
obligations; this module does not assume or assert their conclusions.
-/

noncomputable section
open scoped BigOperators
open Set
namespace HarmonicMeasure.Contact

theorem rational_tangent (z x a : ℝ) (hz : 0≤z)
    (hx : 0<1-z*x) (ha : 0<1-z*a) :
    a/(1-z*a)+(x-a)/(1-z*a)^2 ≤ x/(1-z*x) := by
  have heq : x/(1-z*x)-a/(1-z*a)-(x-a)/(1-z*a)^2 =
      z*(x-a)^2/((1-z*x)*(1-z*a)^2) := by
    field_simp [hx.ne', ha.ne']
    <;> ring_nf
    <;> field_simp [hx.ne', ha.ne']
    <;> ring
  have hnon := div_nonneg (mul_nonneg hz (sq_nonneg (x-a)))
    (mul_pos hx (sq_pos_of_pos ha)).le
  rw [← heq] at hnon
  linarith

theorem comparison_factor_positive {m : ℕ} (hm : 1≤m)
    (eigenvalues : Fin m → ℝ) (h z : ℝ) (htrace : (∑ i, eigenvalues i) = -h)
    (hcontact : ∀ i, 0<1-z*eigenvalues i) : 0<1+h*z/(m : ℝ) := by
  have hm0 : 0<(m : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hsum : 0<∑ i : Fin m, (1-z*eigenvalues i) := by
    apply Finset.sum_pos (fun i _ => hcontact i)
    exact ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hsum_eq : (∑ i : Fin m, (1-z*eigenvalues i)) = (m : ℝ)+z*h := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum, htrace]
    ring
  rw [hsum_eq] at hsum
  have hdiv := div_pos hsum hm0
  convert hdiv using 1 <;> field_simp <;> ring

/-- The exact derivative comparison of log J and log C_m, derived from the
contact factors and trace rather than postulated as a determinant inequality. -/
theorem spectral_log_derivative_bound {m : ℕ} (hm : 1≤m)
    (eigenvalues : Fin m → ℝ) (h z : ℝ) (hz : 0≤z)
    (htrace : (∑ i, eigenvalues i) = -h) (hcontact : ∀ i, 0<1-z*eigenvalues i) :
    -(∑ i, eigenvalues i/(1-z*eigenvalues i)) ≤ h/(1+h*z/(m : ℝ)) := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  have hc := comparison_factor_positive hm eigenvalues h z htrace hcontact
  let a : ℝ := -h/(m : ℝ)
  have ha : 0<1-z*a := by
    convert comparison_factor_positive hm eigenvalues h z htrace hcontact using 1
    dsimp [a]
    ring
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin m) _ =>
    rational_tangent z (eigenvalues i) a hz (hcontact i) ha)
  have hcenter : (∑ i : Fin m, (eigenvalues i-a)) = 0 := by
    rw [Finset.sum_sub_distrib, htrace, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    dsimp [a]
    field_simp [hm0, ha.ne', hc.ne']
    <;> ring
  have hleft : (∑ i : Fin m, (a/(1-z*a)+(eigenvalues i-a)/(1-z*a)^2)) =
      -h/(1+h*z/(m : ℝ)) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div, hcenter, zero_div, add_zero]
    dsimp [a]
    field_simp [hm0, ha.ne', hc.ne']
    <;> ring
  rw [hleft] at hsum
  simpa only [neg_div, neg_neg] using (neg_le_neg hsum)


end HarmonicMeasure.Contact
