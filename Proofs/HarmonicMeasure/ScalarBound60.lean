module

public import HarmonicMeasure.ScalarBound53

@[expose] public section


/-! Shared endpoint: reuse the preceding strip's right endpoint.
The public statement is unchanged from the direct interval certificate. -/

noncomputable section
namespace HarmonicMeasure.Scalar
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem bound_6_0 : ∀ g ∈ Set.Icc (99 / 1000 : ℝ) 1,
    (0 : ℝ) ≤ (32571 / 3312500 : ℝ) + ((1147 / 8000) - (1 / 20000 : ℝ)) * g +
        (1401 / 8000) * g ^ 2 + (-1 / 64) * g ^ 3 +
        ((99 / 1000) * g + (1 / 8) * g ^ 2) * Real.log g := by
  exact bound_5_3

end HarmonicMeasure.Scalar
