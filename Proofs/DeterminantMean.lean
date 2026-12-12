module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.MeanInequalities

@[expose] public section


/-! AM-GM and a quadratic bound for the actual positive-semidefinite determinant.
The spectral identities and weighted AM-GM are Mathlib proofs, reused under
Apache2.0; authors include Alexander Bentkamp, Mohanad Ahmed, and Mathlib
MeanInequalities contributors. -/
noncomputable section
open Set Matrix
open scoped BigOperators
namespace HarmonicMeasure.Analytic

theorem product_le_mean_pow {n : ℕ} (hn : 0<n) (a : Fin n → ℝ)
    (ha : ∀ i,0≤a i) :
    (∏ i,a i)≤((∑ i,a i)/(n : ℝ))^n := by
  have hnR : (0 : ℝ)<n := by exact_mod_cast hn
  have hp : 0≤∏ i,a i := Finset.prod_nonneg (fun i _ => ha i)
  have ham := Real.geom_mean_le_arith_mean Finset.univ (fun _ : Fin n => (1 : ℝ)) a
    (fun _ _ => zero_le_one) (by simpa using hnR) (fun i _ => ha i)
  simp only [Real.rpow_one,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one,one_mul] at ham
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hp _) ham n
  have heq : ((∏ i,a i)^((n : ℝ)⁻¹))^n=∏ i,a i := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hp,inv_mul_cancel₀ hnR.ne',Real.rpow_one]
  rw [heq] at hpow
  exact hpow

theorem posSemidef_det_le_trace_mean {n : ℕ} (hn : 0<n)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosSemidef) :
    A.det≤(A.trace/(n : ℝ))^n := by
  rw [hA.isHermitian.det_eq_prod_eigenvalues,hA.isHermitian.trace_eq_sum_eigenvalues]
  exact product_le_mean_pow hn _ hA.eigenvalues_nonneg

/-- The second-order Bonferroni bound, with natural powers only. -/
theorem one_sub_pow_le_quadratic (n : ℕ) {x : ℝ} (hx : 0≤x) (hx1 : x≤1) :
    (1-x)^n≤1-(n : ℝ)*x+(n : ℝ)*((n : ℝ)-1)/2*x^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hb := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hx1)
    have hc : 0≤(n : ℝ)*((n : ℝ)-1) := by
      by_cases hn : n=0
      · simp [hn]
      · have : (1 : ℝ)≤n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
        positivity
    have hcube : 0≤(n : ℝ)*((n : ℝ)-1)*x^3 := mul_nonneg hc (pow_nonneg hx _)
    rw [pow_succ]
    push_cast
    nlinarith

theorem mean_power_le_trace_quadratic {n : ℕ} (hn : 0<n) {r : ℝ}
    (hr : 0≤r) (hrn : r≤n) :
    (1-r/(n : ℝ))^n≤1-r+r^2/2 := by
  have hnR : (0 : ℝ)<n := by exact_mod_cast hn
  have hb := one_sub_pow_le_quadratic n (div_nonneg hr hnR.le) ((div_le_one hnR).mpr hrn)
  have heq : (n : ℝ)*(r/(n : ℝ))=r := by field_simp
  have hco : (n : ℝ)*((n : ℝ)-1)/2*(r/(n : ℝ))^2≤r^2/2 := by
    have he : (n : ℝ)*((n : ℝ)-1)/2*(r/(n : ℝ))^2=(1-(n : ℝ)⁻¹)*r^2/2 := by
      field_simp
      <;> ring
    rw [he]
    nlinarith [inv_nonneg.mpr hnR.le,sq_nonneg r]
  rw [heq] at hb
  exact hb.trans (by linarith)

end HarmonicMeasure.Analytic
