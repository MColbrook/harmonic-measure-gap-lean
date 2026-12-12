module

public import HarmonicMeasure.ScalarFast

@[expose] public section


/-! Obtain the exact coefficient bound from the shared, kernel-checked table.
The public statement is unchanged from the direct interval certificate. -/

noncomputable section
namespace HarmonicMeasure.Scalar
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem bound_0_1 : ∀ g ∈ Set.Icc (99 / 1000 : ℝ) 1,
    (0 : ℝ) ≤ (32571 / 3312500 : ℝ) +
      ((1867 / 1500 : ℝ) - 1 / 20000) * g +
      (-1589 / 6000 : ℝ) * g ^ 2 + (-7 / 8 : ℝ) * g ^ 3 +
      ((759 / 2000 : ℝ) * g + (11 / 6 : ℝ) * g ^ 2) * Real.log g := by
  intro g hg
  have h := HarmonicMeasure.Scalar.Fast128.table_scaled_row_bound
    (⟨1, by norm_num⟩ : Fin 32) g hg
  convert h using 1 <;>
    norm_num [HarmonicMeasure.Scalar.Fast128.rowData, HarmonicMeasure.Scalar.Fast128.rowArray,
      HarmonicMeasure.Scalar.Fast128.constantK, HarmonicMeasure.Scalar.Fast128.margin] <;> ring

end HarmonicMeasure.Scalar
