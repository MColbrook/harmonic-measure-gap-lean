module

public import HarmonicMeasure.ScalarBound23

@[expose] public section


/-! Shared endpoint: reuse the preceding strip's right endpoint.
The public statement is unchanged from the direct interval certificate. -/

noncomputable section
namespace HarmonicMeasure.Scalar
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem bound_3_0 : ∀ g ∈ Set.Icc (99 / 1000 : ℝ) 1,
    (0 : ℝ) ≤ (32571 / 3312500 : ℝ) + ((22459 / 32000) - (1 / 20000 : ℝ)) * g +
        (-519 / 1280) * g ^ 2 + (-125 / 512) * g ^ 3 +
        ((99 / 400) * g + (25 / 32) * g ^ 2) * Real.log g := by
  exact bound_2_3

end HarmonicMeasure.Scalar
