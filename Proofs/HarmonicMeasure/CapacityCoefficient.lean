module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

@[expose] public section


/-! Explicit algebra for a capacity witness normalized by a regular mass b.
The resulting lower-bound coefficient is independent of b and of the scale. -/
noncomputable section
open scoped ENNReal
namespace HarmonicMeasure.Approximation

 theorem regular_capacity_coefficient (c A q t b R : ℝ) (n : ℕ)
    (hc : 0<c) (hA : 0≤A) (hq : 0≤q) (hqt : q<t)
    (hb : 0<b) (hb1 : b≤1) (hR : 0<R) :
    ENNReal.ofReal ((c*(1+A*q/(t-q)))⁻¹*b*R^n)≤
      (ENNReal.ofReal c*ENNReal.ofReal ((1+(A*b⁻¹)*q/(t-q))/R^n))⁻¹ := by
  have hB : 0≤A*q/(t-q) := div_nonneg (mul_nonneg hA hq) (sub_pos.mpr hqt).le
  have hN : 0<1+A*q/(t-q) := by linarith
  have hNp : 0<1+(A*b⁻¹)*q/(t-q) := by positivity
  have hRp : 0<R^n := pow_pos hR n
  have heq : (1+(A*b⁻¹)*q/(t-q))*b=b+A*q/(t-q) := by field_simp
  have hprod : ((c*(1+A*q/(t-q)))⁻¹*b*R^n)*
      (c*((1+(A*b⁻¹)*q/(t-q))/R^n))≤1 := by
    have heq2 : ((c*(1+A*q/(t-q)))⁻¹*b*R^n)*
        (c*((1+(A*b⁻¹)*q/(t-q))/R^n))=
        (b+A*q/(t-q))/(1+A*q/(t-q)) := by
      field_simp
    rw [heq2]
    exact (div_le_one hN).mpr (by linarith)
  have hD : 0<c*((1+(A*b⁻¹)*q/(t-q))/R^n) := by positivity
  have hle : (c*(1+A*q/(t-q)))⁻¹*b*R^n≤
      (c*((1+(A*b⁻¹)*q/(t-q))/R^n))⁻¹ := by
    simpa only [one_div] using (le_div_iff₀ hD).mpr hprod
  rw [←ENNReal.ofReal_mul hc.le,←ENNReal.ofReal_inv_of_pos hD]
  exact ENNReal.ofReal_le_ofReal hle

end HarmonicMeasure.Approximation
