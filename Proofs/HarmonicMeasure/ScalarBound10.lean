module

public import HarmonicMeasure.ScalarBound03

@[expose] public section


/-! Shared endpoint: reuse the preceding strip's right endpoint.
The public statement is unchanged from the direct interval certificate. -/

noncomputable section
namespace HarmonicMeasure.Scalar
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem bound_1_0 : ∀ g ∈ Set.Icc (99 / 1000 : ℝ) 1,
    (0 : ℝ) ≤ (32571 / 3312500 : ℝ) + ((35363 / 32000) - (1 / 20000 : ℝ)) * g +
        (-11351 / 32000) * g ^ 2 + (-343 / 512) * g ^ 3 +
        ((693 / 2000) * g + (49 / 32) * g ^ 2) * Real.log g := by
  exact bound_0_3

end HarmonicMeasure.Scalar
