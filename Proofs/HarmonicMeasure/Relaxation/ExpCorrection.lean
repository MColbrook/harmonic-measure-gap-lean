module

public import HarmonicMeasure.Relaxation.Minorants

@[expose] public section


noncomputable section
open Set MeasureTheory intervalIntegral
set_option autoImplicit false

namespace HarmonicMeasure.Relaxation

theorem exponential_endpoint_identity {m : ℕ} (hm : 2 ≤ m) (h t : ℝ) :
    endpoint m exponentialWeight h t = (1+expConstant)*h-expConstant +
      (1+h*t/(m : ℝ))^m*(exponentialWeight t/t+exponentialDerivative t) +
      (h^2/(m : ℝ))*(∫ z in (0 : ℝ)..t,
        (1+h*z/(m : ℝ))^(m-1)*(exponentialWeight z+z*exponentialDerivative z)) := by
  have hG : Continuous exponentialWeight := by unfold exponentialWeight; fun_prop
  have hD : Continuous exponentialDerivative := by unfold exponentialDerivative; fun_prop
  have hE : Continuous exponentialSecond := by unfold exponentialSecond; fun_prop
  rw [smooth_endpoint_identity (by omega : 1 ≤ m) exponentialWeight exponentialDerivative
    exponentialSecond hG hD hE exponentialWeight_hasDerivAt
    exponentialDerivative_hasDerivAt h t]
  have hconstant : (h-1)*exponentialWeight 0-exponentialDerivative 0 =
      (1+expConstant)*h-expConstant := by
    simp only [exponentialWeight, exponentialDerivative, neg_zero, Real.exp_zero]
    ring
  rw [hconstant]
  congr 1
  calc
    (∫ z in (0 : ℝ)..t,
        h^2/(m : ℝ)*(1+h*z/(m : ℝ))^(m-1)*
          (exponentialWeight z+z*exponentialDerivative z) -
        (1+h*z/(m : ℝ))^m*(exponentialDerivative z+exponentialSecond z)) =
        ∫ z in (0 : ℝ)..t, (h^2/(m : ℝ))*
          ((1+h*z/(m : ℝ))^(m-1)*(exponentialWeight z+z*exponentialDerivative z)) := by
      apply intervalIntegral.integral_congr
      intro z _
      unfold exponentialDerivative exponentialSecond
      ring
    _ = _ := intervalIntegral.integral_const_mul _ _

theorem exponential_quotient_nonnegative {t : ℝ} (ht : 0 < t) :
    0 ≤ exponentialWeight t/t+exponentialDerivative t := by
  have heq : exponentialWeight t/t+exponentialDerivative t =
      (exponentialWeight t+t*exponentialDerivative t)/t := by
    field_simp [ne_of_gt ht]
    <;> ring
  rw [heq]
  exact div_nonneg (exponential_gamma_nonnegative t) ht.le

theorem exponential_quotient_lower {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    expConstant/t ≤ exponentialWeight t/t+exponentialDerivative t := by
  have hnon := div_nonneg
    (mul_nonneg (show 0 ≤ 1-t by linarith) (Real.exp_pos (-t)).le) ht.le
  have heq : ((1-t)*Real.exp (-t))/t =
      exponentialWeight t/t+exponentialDerivative t-expConstant/t := by
    unfold exponentialWeight exponentialDerivative
    field_simp [ne_of_gt ht]
    <;> ring
  rw [heq] at hnon
  linarith

theorem comparison_kernel_ge_one {m : ℕ} (hm : 2 ≤ m) {h z : ℝ}
    (hh : 0 ≤ h) (hz : 0 ≤ z) (n : ℕ) : 1 ≤ (1+h*z/(m : ℝ))^n := by
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hnon : 0 ≤ h*z/(m : ℝ) := div_nonneg (mul_nonneg hh hz) (by linarith)
  exact one_le_pow₀ (by linarith)

/-- The actual positive integral supplies the quantitative curvature correction. -/
theorem exponential_integral_lower {m : ℕ} (hm : 2 ≤ m) {h t : ℝ}
    (hh : 0 ≤ h) (ht : 0 < t) (ht2 : t ≤ 2) :
    2*expConstant*t ≤ ∫ z in (0 : ℝ)..t,
      (1+h*z/(m : ℝ))^(m-1)*(exponentialWeight z+z*exponentialDerivative z) := by
  have hG : Continuous exponentialWeight := by unfold exponentialWeight; fun_prop
  have hD : Continuous exponentialDerivative := by unfold exponentialDerivative; fun_prop
  have hGamma : Continuous (fun z : ℝ => exponentialWeight z+z*exponentialDerivative z) := by fun_prop
  have hKGamma : Continuous (fun z : ℝ =>
      (1+h*z/(m : ℝ))^(m-1)*(exponentialWeight z+z*exponentialDerivative z)) := by fun_prop
  have hFTC : (∫ z in (0 : ℝ)..t, exponentialWeight z+z*exponentialDerivative z) =
      t*exponentialWeight t := by
    simpa only [zero_mul, sub_zero] using
      (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun z _ => exponential_gamma_hasDerivAt z) (hGamma.intervalIntegrable 0 t))
  have hcompare := intervalIntegral.integral_mono_on (μ := volume) ht.le
    (hGamma.intervalIntegrable 0 t) (hKGamma.intervalIntegrable 0 t) (fun z hz => by
      have hmul := mul_le_mul_of_nonneg_right (comparison_kernel_ge_one hm hh hz.1 (m-1))
        (exponential_gamma_nonnegative z)
      simpa only [one_mul] using hmul)
  rw [hFTC] at hcompare
  have hexp : expConstant ≤ Real.exp (-t) := by
    unfold expConstant
    exact Real.exp_le_exp.mpr (by linarith)
  have hGbound : 2*expConstant ≤ exponentialWeight t := by
    unfold exponentialWeight
    linarith
  have hmul := mul_le_mul_of_nonneg_left hGbound ht.le
  nlinarith

/-- A rational quadratic estimate suffices; no unverified AM-GM or floating
point square-root bound is needed. -/
theorem reciprocal_quadratic_bound {m : ℕ} (hm : 2 ≤ m) (h : ℝ) {t : ℝ} (ht : 0 < t) :
    (2*expConstant/(m : ℝ))*h ≤ expConstant/t+(h^2/(m : ℝ))*(2*expConstant*t) := by
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : 0 < (m : ℝ) := by linarith
  have ha : 0 < expConstant := Real.exp_pos _
  have hpoly : 0 ≤ (m : ℝ)+2*(h*t)^2-2*(h*t) := by
    nlinarith [sq_nonneg (h*t-1/2)]
  have hnon := div_nonneg (mul_nonneg ha.le hpoly) (mul_pos hm0 ht).le
  have heq : expConstant*((m : ℝ)+2*(h*t)^2-2*(h*t))/((m : ℝ)*t) =
      expConstant/t+(h^2/(m : ℝ))*(2*expConstant*t)-(2*expConstant/(m : ℝ))*h := by
    field_simp [ne_of_gt ht, ne_of_gt hm0]
    <;> ring
  rw [heq] at hnon
  linarith

/-- Equation (6.3), the stronger nonlinear exponential minorant, from the
original endpoint functional on its full admissible domain. -/
theorem exponential_strong_lower {m : ℕ} (hm : 2 ≤ m) {h t : ℝ}
    (ht : EndpointAdmissible m h t) :
    (1+expConstant)*h-expConstant +
      (2*expConstant/(m : ℝ))*((max h 0)^2/(1+max h 0)) ≤
        endpoint m exponentialWeight h t := by
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : 0 < (m : ℝ) := by linarith
  have ha : 0 < expConstant := Real.exp_pos _
  have hd : 0 ≤ 2*expConstant/(m : ℝ) := by positivity
  by_cases hh : 0 ≤ h
  · rw [max_eq_left hh]
    let C : ℝ := (1+h*t/(m : ℝ))^m
    let A : ℝ := exponentialWeight t/t+exponentialDerivative t
    let I : ℝ := ∫ z in (0 : ℝ)..t,
      (1+h*z/(m : ℝ))^(m-1)*(exponentialWeight z+z*exponentialDerivative z)
    have hidentity : endpoint m exponentialWeight h t =
        (1+expConstant)*h-expConstant+C*A+(h^2/(m : ℝ))*I :=
      exponential_endpoint_identity hm h t
    have hC : 1 ≤ C := comparison_kernel_ge_one hm hh ht.1.le m
    have hA : 0 ≤ A := exponential_quotient_nonnegative ht.1
    have hI : 2*expConstant*t ≤ I := exponential_integral_lower hm hh ht.1 ht.2.1
    have hfactor : 0 ≤ h^2/(m : ℝ) := div_nonneg (sq_nonneg h) hm0.le
    have hden : 0 < 1+h := by positivity
    rw [hidentity]
    by_cases ht1 : 1 ≤ t
    · have hI2 : 2*expConstant ≤ I := by nlinarith
      have hIa := mul_le_mul_of_nonneg_left hI2 hfactor
      have hIaRearranged : (2*expConstant/(m : ℝ))*h^2 ≤ (h^2/(m : ℝ))*I := by
        convert hIa using 1 <;> ring
      have hq : h^2/(1+h) ≤ h^2 := by
        apply (div_le_iff₀ hden).mpr
        nlinarith [mul_nonneg (sq_nonneg h) hh]
      have hqa := mul_le_mul_of_nonneg_left hq hd
      have hCA : 0 ≤ C*A := mul_nonneg (by linarith) hA
      linarith only [hIaRearranged, hqa, hCA]
    · have ht1' : t ≤ 1 := (lt_of_not_ge ht1).le
      have hAlower : expConstant/t ≤ A := exponential_quotient_lower ht.1 ht1'
      have hCA : A ≤ C*A := by nlinarith [mul_nonneg (by linarith : 0 ≤ C-1) hA]
      have hIa := mul_le_mul_of_nonneg_left hI hfactor
      have hrational := reciprocal_quadratic_bound hm h ht.1
      have hq : h^2/(1+h) ≤ h := (div_le_iff₀ hden).mpr (by nlinarith)
      have hqa := mul_le_mul_of_nonneg_left hq hd
      nlinarith
  · have hh' : h ≤ 0 := (lt_of_not_ge hh).le
    simpa only [max_eq_right hh', zero_pow (by decide : (2 : ℕ) ≠ 0),
      add_zero, zero_div, mul_zero] using exponential_affine_lower hm ht

theorem exponential_gamma_at_two :
    exponentialWeight 2+2*exponentialDerivative 2 = 0 := by
  unfold exponentialWeight exponentialDerivative expConstant
  ring


end HarmonicMeasure.Relaxation
