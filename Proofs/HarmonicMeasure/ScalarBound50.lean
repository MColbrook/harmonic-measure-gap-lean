module

public import HarmonicMeasure.ScalarBound43

@[expose] public section


/-! Shared endpoint: reuse the preceding strip's right endpoint.
The public statement is unchanged from the direct interval certificate. -/

noncomputable section
namespace HarmonicMeasure.Scalar
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem bound_5_0 : ∀ g ∈ Set.Icc (99 / 1000 : ℝ) 1,
    (0 : ℝ) ≤ (32571 / 3312500 : ℝ) + ((10347 / 32000) - (1 / 20000 : ℝ)) * g +
        (-3391 / 32000) * g ^ 2 + (-27 / 512) * g ^ 3 +
        ((297 / 2000) * g + (9 / 32) * g ^ 2) * Real.log g := by
  exact bound_4_3

end HarmonicMeasure.Scalar
