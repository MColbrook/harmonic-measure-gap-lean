module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section


/-! Elementary absorption of the actual logarithmic entropy correction. -/
namespace HarmonicMeasure.Analytic

theorem logarithm_affine_upper {y b : ℝ} (hy : 0<y) (hb : 0<b) :
    Real.log y≤y/b+Real.log b-1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hy hb)
  rw [Real.log_div hy.ne' hb.ne'] at h
  linarith

theorem logarithmic_self_bound {y a c : ℝ} (ha : 0≤a) (hc : 0<c)
    (h : y≤a+c*Real.log (max 1 y)) :
    y≤2*a+2*c*max (Real.log (2*c)-1) 0+1 := by
  by_cases hy : y≤1
  · have hmax : 0≤max (Real.log (2*c)-1) 0 := le_max_right _ _
    have hp := mul_nonneg (by positivity : 0≤2*c) hmax
    linarith
  · have hy' : 1≤y := (lt_of_not_ge hy).le
    rw [max_eq_right hy'] at h
    have hl := logarithm_affine_upper (by linarith : 0<y) (by positivity : 0<2*c)
    have hm := mul_le_mul_of_nonneg_left hl hc.le
    have he : c*(y/(2*c))=y/2 := by field_simp
    have he' : c*(y/(2*c)+Real.log (2*c)-1)=y/2+c*(Real.log (2*c)-1) := by rw [mul_sub,mul_add,he];ring
    rw [he'] at hm
    have hcmax := mul_le_mul_of_nonneg_left (le_max_left (Real.log (2*c)-1) 0) hc.le
    linarith

end HarmonicMeasure.Analytic
