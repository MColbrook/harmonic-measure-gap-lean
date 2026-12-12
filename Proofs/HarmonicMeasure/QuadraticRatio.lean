module

public import HarmonicMeasure.ContactRatio
public import Mathlib.Tactic

@[expose] public section


/-! Uniform quadratic cancellation of the determinant ratio at zero.
The two products have the same actual constant and linear coefficients.
The estimates are finite algebra and use no floating-point evaluation. -/

noncomputable section
open Set
open scoped BigOperators

namespace HarmonicMeasure.Contact

theorem card_le_three_pow (n : ℕ) : (n : ℝ)≤(3 : ℝ)^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hp : (1 : ℝ)≤(3 : ℝ)^n := one_le_pow₀ (by norm_num)
    rw [Nat.cast_succ, pow_succ]
    linarith

/-- Every finite affine product has a uniformly bounded quadratic remainder
when all scaled coefficients lie in the unit interval in absolute value. -/
theorem prod_affine_remainder_bound {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ι → ℝ) (L z : ℝ) (hL : 0≤L) (hz : 0≤z)
    (hzL : z*L≤1) (ha : ∀ i∈s, |a i|≤L) :
    |(∏ i∈s, (1+z*a i))-1-z*(∑ i∈s, a i)|≤(3 : ℝ)^s.card*(z*L)^2 := by
  revert ha
  induction s using Finset.induction_on with
  | empty =>
    intro ha
    simpa using sq_nonneg (z*L)
  | @insert i s hi ih =>
    intro ha
    have hai : |a i|≤L := ha i (Finset.mem_insert_self i s)
    have has : ∀ j∈s, |a j|≤L := fun j hj => ha j (Finset.mem_insert_of_mem hj)
    have ihs := ih has
    have hsum : |∑ j∈s, a j|≤(s.card : ℝ)*L := by
      calc
        _ ≤ ∑ j∈s, |a j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j∈s, L := Finset.sum_le_sum has
        _ = _ := by simp
    have hfac : |1+z*a i|≤2 := by
      have hm := mul_le_mul_of_nonneg_left hai hz
      calc
        |1+z*a i|≤|1|+|z*a i| := abs_add_le _ _
        _ = 1+z * |a i| := by rw [abs_mul, abs_of_nonneg hz]; norm_num
        _ ≤ 2 := by linarith
    have heq : (1+z*a i)*(∏ j∈s, (1+z*a j))-1-z*(a i+∑ j∈s, a j) =
        (1+z*a i)*((∏ j∈s, (1+z*a j))-1-z*(∑ j∈s, a j))+
          z^2*a i*(∑ j∈s, a j) := by ring
    have hlast : z^2 * |a i| * |∑ j∈s, a j|≤(z^2*L)*((s.card : ℝ)*L) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hai (sq_nonneg z)) hsum
        (abs_nonneg _) (mul_nonneg (sq_nonneg z) hL)
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.card_insert_of_notMem hi, heq]
    calc
      _ ≤ |1+z*a i| * |(∏ j∈s, (1+z*a j))-1-z*(∑ j∈s, a j)|+
          z^2 * |a i| * |∑ j∈s, a j| := by
        have hx := abs_add_le ((1+z*a i)*((∏ j∈s, (1+z*a j))-1-z*(∑ j∈s, a j)))
          (z^2*a i*(∑ j∈s, a j))
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg z)] at hx
        exact hx
      _ ≤ 2*((3 : ℝ)^s.card*(z*L)^2)+(z^2*L)*((s.card : ℝ)*L) :=
        add_le_add (mul_le_mul hfac ihs (abs_nonneg _) (by norm_num)) hlast
      _ = (2*(3 : ℝ)^s.card+(s.card : ℝ))*(z*L)^2 := by ring
      _ ≤ (3 : ℝ)^(s.card+1)*(z*L)^2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        rw [pow_succ]
        linarith [card_le_three_pow s.card]

/-- Literal same-first-coefficient comparison of the two determinants. -/
theorem determinant_difference_quadratic {m : ℕ} (hm : 1≤m)
    (eigenvalues : Fin m → ℝ) (h L z : ℝ)
    (htrace : (∑ i, eigenvalues i) = -h) (hL : 0≤L)
    (hbound : ∀ i, |eigenvalues i|≤L) (hz : 0≤z) (hzL : z*L≤1) :
    |(1+h*z/(m : ℝ))^m-(∏ i, (1-z*eigenvalues i))|≤
      2*(3 : ℝ)^m*(z*L)^2 := by
  have hmpos : 0<(m : ℝ) := by exact_mod_cast hm
  have hsum : |h|≤(m : ℝ)*L := by
    have hs : |∑ i : Fin m, eigenvalues i|≤(m : ℝ)*L := by
      calc
        _ ≤ ∑ i : Fin m, |eigenvalues i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin m, L := Finset.sum_le_sum (fun i _ => hbound i)
        _ = _ := by simp
    simpa only [htrace, abs_neg] using hs
  have hmean : |h/(m : ℝ)|≤L := by
    rw [abs_div, abs_of_pos hmpos]
    exact (div_le_iff₀ hmpos).mpr (by nlinarith [hsum])
  have ha := prod_affine_remainder_bound Finset.univ (fun i : Fin m => -eigenvalues i)
    L z hL hz hzL (fun i _ => by simpa only [abs_neg] using hbound i)
  have hb := prod_affine_remainder_bound Finset.univ (fun _i : Fin m => h/(m : ℝ))
    L z hL hz hzL (fun _ _ => hmean)
  have hneg : (∑ i : Fin m, -eigenvalues i)=h := by rw [Finset.sum_neg_distrib, htrace, neg_neg]
  have hmeanSum : (∑ _i : Fin m, h/(m : ℝ))=h := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hmpos.ne']
  have hprod : (∏ _i : Fin m, (1+z*(h/(m : ℝ)) ))=(1+h*z/(m : ℝ))^m := by
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    ring
  simp only [Finset.card_univ, Fintype.card_fin, hneg] at ha
  simp only [Finset.card_univ, Fintype.card_fin, hprod, hmeanSum] at hb
  have hpa : (∏ i : Fin m, (1+z*(-eigenvalues i))) = ∏ i : Fin m, (1-z*eigenvalues i) := by
    apply Finset.prod_congr rfl
    intro i _
    ring
  rw [hpa] at ha
  have heq : (1+h*z/(m : ℝ))^m-(∏ i, (1-z*eigenvalues i)) =
      ((1+h*z/(m : ℝ))^m-1-z*h)-((∏ i, (1-z*eigenvalues i))-1-z*h) := by ring
  rw [heq]
  exact (abs_sub _ _).trans (by linarith [ha,hb])

/-- A uniform quadratic ratio estimate follows from the actual finite products.
The constant is explicit and valid even when L=0. -/
theorem jacobianRatio_quadratic_bound {m : ℕ} (hm : 1≤m)
    (eigenvalues : Fin m → ℝ) (h L z : ℝ)
    (htrace : (∑ i, eigenvalues i) = -h) (hL : 0≤L)
    (hbound : ∀ i, |eigenvalues i|≤L) (hz : 0≤z) (hzL : z*L≤1/2) :
    |1-jacobianRatio eigenvalues h z|≤
      (2*(3 : ℝ)^m/(1/2 : ℝ)^m)*(z*L)^2 := by
  have hmpos : 0<(m : ℝ) := by exact_mod_cast hm
  have hsum : |h|≤(m : ℝ)*L := by
    have hs : |∑ i : Fin m, eigenvalues i|≤(m : ℝ)*L := by
      calc
        _ ≤ ∑ i : Fin m, |eigenvalues i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin m, L := Finset.sum_le_sum (fun i _ => hbound i)
        _ = _ := by simp
    simpa only [htrace, abs_neg] using hs
  have hmean : |h/(m : ℝ)|≤L := by
    rw [abs_div, abs_of_pos hmpos]
    exact (div_le_iff₀ hmpos).mpr (by nlinarith [hsum])
  have hbase : (1/2 : ℝ)≤1+h*z/(m : ℝ) := by
    have hb := mul_le_mul_of_nonneg_right (abs_le.mp hmean).1 hz
    have heq : h*z/(m : ℝ)=(h/(m : ℝ))*z := by ring
    rw [heq]
    nlinarith [hb,hzL]
  have hClow : (1/2 : ℝ)^m≤(1+h*z/(m : ℝ))^m := by gcongr
  have hDpos : 0<(1/2 : ℝ)^m := by positivity
  have hCpos : 0<(1+h*z/(m : ℝ))^m := hDpos.trans_le hClow
  have hdiff := determinant_difference_quadratic hm eigenvalues h L z htrace hL hbound hz
    (by linarith : z*L≤1)
  have heq : 1-jacobianRatio eigenvalues h z =
      ((1+h*z/(m : ℝ))^m-(∏ i, (1-z*eigenvalues i)))/(1+h*z/(m : ℝ))^m := by
    unfold jacobianRatio
    rw [sub_div, div_self hCpos.ne']
  rw [heq,abs_div,abs_of_pos hCpos]
  calc
    _ ≤ (2*(3 : ℝ)^m*(z*L)^2)/(1+h*z/(m : ℝ))^m :=
      div_le_div_of_nonneg_right hdiff hCpos.le
    _ ≤ (2*(3 : ℝ)^m*(z*L)^2)/(1/2 : ℝ)^m :=
      div_le_div_of_nonneg_left (by positivity) hDpos hClow
    _ = _ := by ring


end HarmonicMeasure.Contact
