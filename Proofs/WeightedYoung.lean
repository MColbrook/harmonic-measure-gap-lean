module

public import Mathlib.Tactic

@[expose] public section


/-! Weighted Young inequality used with the actual Jacobian defect. -/
namespace HarmonicMeasure.Analytic

theorem weighted_young {E ε a b : ℝ} (hE : 0≤E) (hE1 : E≤1) (hε : 0<ε) :
    2*E*a*b≤ε*E*a^2+ε⁻¹*b^2 := by
  have hs := mul_nonneg (inv_nonneg.mpr hε.le) (sq_nonneg (ε*a-b))
  have he : ε⁻¹*(ε*a-b)^2=ε*a^2-2*a*b+ε⁻¹*b^2 := by field_simp;ring
  rw [he] at hs
  have hbase : 2*a*b≤ε*a^2+ε⁻¹*b^2 := by linarith
  have hm := mul_le_mul_of_nonneg_left hbase hE
  have hb := mul_le_mul_of_nonneg_right hE1 (mul_nonneg (inv_nonneg.mpr hε.le) (sq_nonneg b))
  nlinarith only [hm,hb]

end HarmonicMeasure.Analytic
